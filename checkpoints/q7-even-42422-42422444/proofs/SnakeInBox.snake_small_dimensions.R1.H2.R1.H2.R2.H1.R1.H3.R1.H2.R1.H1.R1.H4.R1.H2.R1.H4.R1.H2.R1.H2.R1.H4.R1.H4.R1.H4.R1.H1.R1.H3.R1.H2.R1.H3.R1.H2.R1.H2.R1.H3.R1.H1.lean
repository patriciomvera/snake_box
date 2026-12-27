import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s42690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965107179572) (lf 7674728341350577111096) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8265006130714777223212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 954875284410613892) (lf 123153356161114) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 9060679780) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 1130488178260787212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3383707) (lf 7969822176946659196936) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 954848890963263516) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 864793389747929146) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522401300) (lf 1103503964563554326) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3359031) (lf 8191264172823892541452) (lf 3359031) (lf 3359031))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 105561572966464) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 1103483075184492586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539303) (lf 6272640667264605274138) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597573) (lf 918836587893719098) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 954857687458938924) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712327) (lf 123153356243040) (lf 1712327) (lf 1712327)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 9060728952) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1008905281033994292) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1130517865075179532) (lf 14027448523) (lf 14027448523)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 3557007381) (lf 85769960849436) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 8265105217603160948794) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1130534358689366042) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 117653784674344) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705567) (lf 112158239932492) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321433) (lf 1130511270421233712) (lf 15101321433) (lf 15101321433)) (node (lf 3252619) (lf 7010528450110397169700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 105561572507659) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 94565114347564) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1103464381204840456) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 7895981168451274506268) (lf 385055) (lf 385055)) (node (lf 106114751783085) (lf 864791190724673590) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791076880) (lf 1130504671472320532) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3473693) (lf 6125012663782550487052) (lf 3473693) (lf 3473693))) (node (node (lf 954862087049461892) (lf 1008900880973791272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 102262635315258) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1130514568150859812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833))) (node (node (lf 15033958544) (lf 8053882920) (lf 15033958544) (lf 15033958544)) (node (lf 4362592305) (lf 1008922873220038740) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 1130511270958104632) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771236081692) (lf 7969903257133114802212) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 73735) (lf 117656200593419) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 837768493851426868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112163810721930) (lf 1103489669972656136) (lf 112163810721930) (lf 112163810721930)) (node (lf 1040505) (lf 7969732104954111623176) (lf 1040505) (lf 1040505))) (node (node (lf 5435957261) (lf 7896044218846057807900) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 100062672404534) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 3260715) (lf 7453232280287582666764) (lf 3260715) (lf 3260715))) (node (node (lf 5972877333) (lf 918834384642424872) (lf 5972877333) (lf 5972877333)) (node (lf 8120639541) (lf 105559962107968) (lf 8120639541) (lf 8120639541)) (node (lf 15101272277) (lf 1130507971215212582) (lf 15101272277) (lf 15101272277)) (node (lf 3440987) (lf 7969822184643240591382) (lf 3440987) (lf 3440987))) (node (node (lf 29140078370853) (lf 7084369473998944649260) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 1008923970986836054) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 1130514569895690302) (lf 61030076833871) (lf 61030076833871)) (node (lf 9329115176) (lf 8781478932684030279718) (lf 9329115176) (lf 9329115176))))) (node (node (node (node (lf 286727) (lf 98964502642699) (lf 8191327247407931654200) (lf 286727)) (node (lf 95668720124038) (lf 864785694508711980) (lf 95668720124038) (lf 95668720124038)) (node (lf 12027736546106338197510) (lf 7114375258) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 679987) (lf 1103500669249847366) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 8456536075) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 954862085102796852) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 1103475376589717516) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3293449) (lf 8191327221019652587528) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 963856089278496796) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 864793391492759610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109332) (lf 1130494776270176282) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3359035) (lf 6124994653782087483412) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 105561572507688) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 963882476483821644) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 1130512369530224682) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457387) (lf 7969822186842263846938) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597575) (lf 102263910350906) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 963864885371519020) (lf 1400875) (lf 1400875)) (node (lf 1630345) (lf 8456552548) (lf 1630345) (lf 1630345)) (node (lf 1728691) (lf 1130534362850115672) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 810733698323644444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 98964503052340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 85770363519004) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 102261427224634) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130496975964553252) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162439) (lf 7453232284685629177876) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 117656200593448) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 112158642733132) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 1130514568956166192) (lf 1859683) (lf 1859683)) (node (lf 3473785) (lf 7453277329477995986980) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630683653) (lf 112159246762060) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 94566053888044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979623499) (lf 1103472077786349576) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577642678) (lf 7010438362724686807048) (lf 16577642678) (lf 16577642678))) (node (node (lf 1187975) (lf 774704906270769180) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 918834387595395126) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 1130512368053829652) (lf 15101206735) (lf 15101206735)) (node (lf 3195173) (lf 7010456379322219577356) (lf 3195173) (lf 3195173))) (node (node (lf 5838659603) (lf 94566456066088) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 918839883811356736) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 1130522264732368932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3342673) (lf 7010501420816051503126) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 8456552488) (lf 2886000675) (lf 2886000675)) (node (lf 12953526449) (lf 116555346919508) (lf 12953526449) (lf 12953526449)) (node (lf 61030076801099) (lf 1103496270263746616) (lf 61030076801099) (lf 61030076801099)) (node (lf 94560953106443) (lf 6789167522324991524902) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1122439) (lf 8053800967) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 7822284277342989189172) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 1130514566271811592) (lf 44535388921869) (lf 44535388921869)) (node (lf 991297) (lf 7010510420318724866056) (lf 991297) (lf 991297))) (node (node (lf 9731940489) (lf 7896071240443822080028) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 1008906380142968886) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1103483073842315286) (lf 14430150867) (lf 14430150867)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861))) (node (node (lf 3825377289) (lf 100063611633704) (lf 3825377289) (lf 3825377289)) (node (lf 8120639529) (lf 1008911876358930496) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275530) (lf 1130512369261789222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293535) (lf 8191210135125922136086) (lf 3293535) (lf 3293535))) (node (node (lf 88253503491431971867082756) (lf 819749698234925100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1008923972731666518) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 1130522266477199422) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 810742499986800684) (lf 7231952432688632627242) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 286739) (lf 100064618692662) (lf 8191327250706466537534) (lf 286739)) (node (lf 26940786663461) (lf 918828890037256236) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036163) (lf 8456585306) (lf 14430036163) (lf 14430036163)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 9060728934) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 963869283015376948) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103483073171226636) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 85769021243420) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 918836585679126586) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1130504671874973722) (lf 52232775721031) (lf 52232775721031)) (node (lf 3506491) (lf 7453160227091591118868) (lf 3506491) (lf 3506491))) (node (node (lf 102264984453258) (lf 112158239719464) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126002723126591642) (lf 963882478899740748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160269340878) (lf 1130522265135022122) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309935) (lf 6789149506826970382372) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 102262634921995) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 94564845830188) (lf 58826892337187) (lf 58826892337187)) (node (lf 1777861) (lf 8053932134) (lf 1777861) (lf 1777861)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 85768618180636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055115281) (lf 7527109351664846848054) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714439) (lf 1130493676355878932) (lf 16040714439) (lf 16040714439)) (node (lf 3195163) (lf 6493929530858903093260) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283283) (lf 810742494416699432) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 1008908577824047162) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130504672546062372) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293511) (lf 7969822183543728963604) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 8053801000) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 963886876543598676) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024067) (lf 1130522265537675312) (lf 6913024067) (lf 6913024067)) (node (lf 3416479) (lf 7453313358275015016484) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 116556286296071) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 94566456688684) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1103475376321282056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 6272586614173472079880) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 810733701544968220) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 1712333) (lf 1103500665894404116) (lf 1712333) (lf 1712333)) (node (lf 3260711) (lf 6789140486433576091660) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279781031942) (lf 954862082686615592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825655849) (lf 7896161332227578953792) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 1130534359360454692) (lf 8120901719) (lf 8120901719)) (node (lf 3473749) (lf 6272640665065582018582) (lf 3473749) (lf 3473749))) (node (node (lf 15235063971) (lf 6862999537914772619308) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 116556689129556) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1103503966845255736) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 102263909990440) (lf 8781442903887011250214) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1122313) (lf 9060728922) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 864790091213045812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495237412451287052) (lf 1130522262853320712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195139) (lf 6494019600652427411464) (lf 3195139) (lf 3195139))) (node (node (lf 1187977) (lf 7896125283639350624284) (lf 1187977) (lf 1187977)) (node (lf 1387139475112869924) (lf 100064014663734) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 1103489670912180246) (lf 14430134419) (lf 14430134419)) (node (lf 3309873) (lf 7231952416195958210572) (lf 3309873) (lf 3309873))) (node (node (lf 1261056277933637652) (lf 102260621656104) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105565532897460) (lf 105560230625344) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461))) (node (node (lf 98967590576290) (lf 837764094731173932) (lf 98967590576290) (lf 98967590576290)) (node (lf 11953868503918561476612) (lf 117656200708182) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1958097) (lf 1130512371275055172) (lf 1958097) (lf 1958097)) (node (lf 94567060668460) (lf 7453367404769078444074) (lf 94567060668460) (lf 94567060668460))))) (node (node (node (node (lf 1106053) (lf 100063611633675) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564253893) (lf 123153758847072) (lf 14564253893) (lf 14564253893)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 9329115242) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 98964100300852) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 6789068428839538032652) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 1008892086491807772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 954865382295502906) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 1130514567479771162) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244351) (lf 6125057704176870785044) (lf 3244351) (lf 3244351))) (node (node (lf 1279038238836817932) (lf 116555078336552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 1008918474770874444) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338137) (lf 1130504673351368752) (lf 6510338137) (lf 6510338137)) (node (lf 3424627) (lf 7969741127546529169444) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 105562176946240) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1008900881242652716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564335753) (lf 1103458883646619656) (lf 14564335753) (lf 14564335753)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 6641602571436743295004) (lf 385035) (lf 385035)) (node (lf 11215841098488869093392) (lf 837769594302578742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513262256791076940) (lf 1130496974890811412) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 117110136283269) (lf 918828887084204072) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 102263037919290) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1130511269615927332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3342667) (lf 8781623037976501747732) (lf 3342667) (lf 3342667))) (node (node (lf 15101075601) (lf 123153356161064) (lf 15101075601) (lf 15101075601)) (node (lf 105565935550638) (lf 116556286345300) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542244) (lf 1130534360165761072) (lf 195719848542244) (lf 195719848542244)) (node (lf 9329115143) (lf 8191237164420267802660) (lf 9329115143) (lf 9329115143)))) (node (node (node (lf 13221601413) (lf 116557293273172) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 819754095341912116) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 1103483072902791176) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523735103) (lf 6493992579054663139336) (lf 8523735103) (lf 8523735103))) (node (node (lf 927837190414745734) (lf 810733703289798684) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959840787) (lf 963870382527004726) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 1130488178931875862) (lf 15101206673) (lf 15101206673)) (node (lf 3457321) (lf 7969732107153134878732) (lf 3457321) (lf 3457321))) (node (node (lf 963870385950048390) (lf 98964099989544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543157) (lf 954868682575216704) (lf 4362543157) (lf 4362543157)) (node (lf 8120967257) (lf 1130500274633703462) (lf 8120967257) (lf 8120967257)) (node (lf 3408215) (lf 7969759134248457289750) (lf 3408215) (lf 3408215))) (node (node (lf 12013887651) (lf 810742496966901804) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 117654590013526) (lf 14161584323) (lf 14161584323)) (node (lf 1941677) (lf 1103489673596534846) (lf 1941677) (lf 1941677)) (node (lf 6845431819) (lf 7453313359374526644262) (lf 6845431819) (lf 6845431819)))) (node (node (node (lf 79174032212100) (lf 123154362990688) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 918833288083767348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260675) (lf 7453277314084833198088) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 7896161312436369653788) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112755220) (lf 100064014712886) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972254741) (lf 1103496267982045206) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424565) (lf 7969849200743446724620) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 102262634922024) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 105561170165824) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1130525563401519142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506533) (lf 6493992588950267789338) (lf 3506533) (lf 3506533))) (node (node (lf 98967590576260) (lf 837764097147093036) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747289283) (lf 117656200757334) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941681) (lf 1130517868833275972) (lf 1941681) (lf 1941681)) (node (lf 94567329153068) (lf 7969849220534656024624) (lf 94567329153068) (lf 94567329153068)))))) (node (node (node (node (node (lf 155653) (lf 98964099989515) (lf 8191246182614638837816) (lf 155653)) (node (lf 88859811120685952419553286) (lf 864785693166534700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 123153758814298) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 8053882891) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 954862083760619572) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1103472078054785036) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178761) (lf 8781478916191355863048) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 954848891365916700) (lf 3422773267) (lf 3422773267)) (node (lf 1098979476296319140) (lf 864793389882146874) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 117112149942421) (lf 1130525562327777302) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408183) (lf 7969930265536739541004) (lf 3408183) (lf 3408183))) (node (node (lf 85232590831888008332066826) (lf 105559827677224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 954875277900152908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 1130504672948715562) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359083) (lf 6789149501329412243482) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138823) (lf 102263641817146) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 963864884297777196) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027382921) (lf 123153758896224) (lf 14027382921) (lf 14027382921)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 8456699915) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 98964100382772) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1130525561656688652) (lf 14027448519) (lf 14027448519)) (node (lf 3227925) (lf 7674512144379207122956) (lf 3227925) (lf 3227925))) (node (node (lf 5704491029) (lf 85770363502620) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 963872582892437562) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1103473179177041956) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178821) (lf 7674584206371291693076) (lf 3178821) (lf 3178821))) (node (node (lf 10537312397) (lf 1008923970718318632) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 112158642585676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 1103490772168654896) (lf 15101321425) (lf 15101321425)) (node (lf 3375481) (lf 7969759141945038684196) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 105562445430848) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 94566053871660) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 1130485978969063432) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798647) (lf 6124994647185017716744) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 774704903854850076) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 864791191127326774) (lf 11879702701) (lf 11879702701)) (node (lf 1513262256791060496) (lf 1103486372243030036) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 7822230220957683957892) (lf 94564845453352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 102263037968442) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1103496268921569316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211601) (lf 6125057705276382412822) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 8456536104) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 116555346903124) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 1103490772705525816) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 85770967695388) (lf 7969930278730879074340) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 188423) (lf 123154631229530) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 837768494790950964) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263322349706) (lf 1103490769484300296) (lf 113263322349706) (lf 113263322349706)) (node (lf 1040481) (lf 6272640657369000624136) (lf 1040481) (lf 1040481))) (node (node (lf 3288473609) (lf 837755300651417628) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 100063611928630) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 3309867) (lf 7969741114352389636108) (lf 3309867) (lf 3309867))) (node (node (lf 3825393673) (lf 963870381587218472) (lf 3825393673) (lf 3825393673)) (node (lf 4362543145) (lf 105560230543424) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687700) (lf 1103489671985922086) (lf 123159866687700) (lf 123159866687700)) (node (lf 3473755) (lf 7305766419586253045782) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 819749696221659180) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 1008923971121053782) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 1103496270666399806) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060728872) (lf 7969849215037097885734) (lf 9060728872) (lf 9060728872))))) (node (node (node (node (lf 155659) (lf 837769590141796359) (lf 8781623057767711047736) (lf 155659)) (node (lf 100066766635142) (lf 864785694911365164) (lf 100066766635142) (lf 100066766635142)) (node (lf 12027736550504384708614) (lf 8053899354) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1666396739890462770) (lf 1103503967784779846) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 9329164388) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 954862085505450036) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 8781623031379431981064) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 963856090218020892) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 7896125300132025040954) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098995421161226388) (lf 1130496975293464602) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391803) (lf 6272568606372032331796) (lf 3391803) (lf 3391803))) (node (node (lf 85772310036618) (lf 963882476215304232) (lf 85772310036618) (lf 85772310036618)) (node (lf 1126004372998078634) (lf 8265105227498765598796) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269340878) (lf 1130514568553513002) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506539) (lf 7969849208440028119066) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204363) (lf 102261695397899) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 963864886311043116) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564335813) (lf 8053932132) (lf 14564335813) (lf 14564335813)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 819740897712603164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 98964100431924) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1103466581033435156) (lf 14966972619) (lf 14966972619)) (node (lf 3293463) (lf 5682272791614206427148) (lf 3293463) (lf 3293463))) (node (node (lf 83418980840616371454885892) (lf 85769960898588) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 102261695660090) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1103478676735262756) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211591) (lf 7969759133148945661972) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 123151745499176) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 963886874530332756) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 1103496269726875696) (lf 6913040483) (lf 6913040483)) (node (lf 3539321) (lf 7674638258362913259556) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 112159515197516) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654346) (lf 94566456541228) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829174300739) (lf 1130493675550572552) (lf 58829174300739) (lf 58829174300739)) (node (lf 8120901689) (lf 7453160220494521352200) (lf 8120901689) (lf 8120901689))) (node (node (lf 1433745) (lf 7084360458003596869660) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 918834387998048310) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 1130514567077117972) (lf 1712335) (lf 1712335)) (node (lf 3162407) (lf 7453178237092054122508) (lf 3162407) (lf 3162407))) (node (node (lf 3691241495) (lf 819754091852234792) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 918839884214009920) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 1103503965503078436) (lf 5973401685) (lf 5973401685)) (node (lf 3375445) (lf 7231862349700968775702) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 8053932072) (lf 11208532131) (lf 11208532131)) (node (lf 106115624272048) (lf 116556286443604) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076604459) (lf 1130517868027969592) (lf 61030076604459) (lf 61030076604459)) (node (lf 94567328481320) (lf 6789194543922755797030) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1237127) (lf 8053800971) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 7896071253637961613364) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 1103496267042521096) (lf 42336231399437) (lf 42336231399437)) (node (lf 794689) (lf 7453232278088559411208) (lf 794689) (lf 794689))) (node (node (lf 1187981) (lf 864776897073512476) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 1008906380545622070) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1130504671606538262) (lf 14295916739) (lf 14295916739)) (node (lf 3178801) (lf 7010555458514021908492) (lf 3178801) (lf 3178801))) (node (node (lf 5972860937) (lf 100064014286888) (lf 5972860937) (lf 5972860937)) (node (lf 106115288719541) (lf 1008911876761583680) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 1103492970520854566) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 819749698637578284) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 117654590095446) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040706222) (lf 1130525565012131902) (lf 16040706222) (lf 16040706222)) (node (lf 837764092583575559) (lf 7453313361573549899818) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 548883) (lf 100062672109579) (lf 8781623061066245931070) (lf 548883)) (node (lf 31338833174565) (lf 918828890439909420) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430101703) (lf 8456699994) (lf 14430101703) (lf 14430101703)) (node (lf 2007251) (lf 1103500669518282826) (lf 2007251) (lf 2007251))) (node (node (lf 42334217674757) (lf 8456552459) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449600047) (lf 963869284357554228) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130504670935449612) (lf 7449747535) (lf 7449747535)) (node (lf 3293453) (lf 6124985642184786214924) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 85769960767516) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 918836586618650682) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1130507970409906202) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522875) (lf 7969669061156398088212) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 112158642372648) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 112158239834188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967029966) (lf 1130525563669954602) (lf 14967029966) (lf 14967029966)) (node (lf 3482023) (lf 7010510435711887654948) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 102263910498362) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 94565114265644) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564237449) (lf 8456585318) (lf 14564237449) (lf 14564237449)) (node (lf 8523817079) (lf 6493884492663606050824) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 85769020833820) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 837769592289312822) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 1103473178103300116) (lf 16040845519) (lf 16040845519)) (node (lf 3244315) (lf 6789077436038792790028) (lf 3244315) (lf 3244315))) (node (node (lf 99516339626117) (lf 819749693805658152) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322647) (lf 1008908579166224442) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 1103486373316771876) (lf 135804653068487) (lf 135804653068487)) (node (lf 3342663) (lf 7969849205141493235732) (lf 3342663) (lf 3342663))) (node (node (lf 12953297041) (lf 8456454184) (lf 12953297041) (lf 12953297041)) (node (lf 864796144299327662) (lf 963886876946251860) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913024035) (lf 1103503966308384816) (lf 6913024035) (lf 6913024035)) (node (lf 3359103) (lf 7674674287159932289060) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 116557293224020) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 7084369478396991160372) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1130496974085505032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007277) (lf 6789095448238279049224) (lf 2007277) (lf 2007277))) (node (node (lf 1433735) (lf 810733701679185948) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 954863184614424630) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1103503964429336596) (lf 15101206733) (lf 15101206733)) (node (lf 3309863) (lf 7010501415318493364236) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 963869282075574312) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136297) (lf 8265096213702441074752) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 1103475378334548006) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490133) (lf 6789149499130388987926) (lf 3490133) (lf 3490133))) (node (node (lf 11476983971) (lf 7084360466799689891884) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 116556689244244) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1130525564609478712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9328869416) (lf 7010591501604692099110) (lf 9328869416) (lf 9328869416)))) (node (node (node (lf 2751537157) (lf 9329164378) (lf 2751537157) (lf 2751537157)) (node (lf 130303739076749) (lf 864790091615698996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920055308) (lf 1103503963624030216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3219847) (lf 6789167505832317108232) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 918820093004709916) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 100063612026934) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 963886882651390098) (lf 1130512368188047382) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326257) (lf 7453313345080875483148) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1008908577555300392) (lf 1269787) (lf 1269787)) (node (lf 12416630964) (lf 105561170149440) (lf 12416630964) (lf 12416630964)) (node (lf 53332690034775) (lf 1103500667102363686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391845) (lf 8191327228716233981974) (lf 3391845) (lf 3391845))) (node (node (lf 94569074278532) (lf 8264979109117012951084) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512599404548) (lf 117655798071382) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1958065) (lf 1103492972534120516) (lf 1958065) (lf 1958065)) (node (lf 94566053412875) (lf 7453313364872084783152) (lf 94566053412875) (lf 94566053412875))))) (node (node (node (node (lf 1138821) (lf 100064887242806) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 954857685714108460) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630405) (lf 123152416686176) (lf 1630405) (lf 1630405)) (node (lf 2023635) (lf 1103500669920936016) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 9060728938) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 98964502954036) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1008892086894460956) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 954865383637680186) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 1130517866014703642) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277119) (lf 6272631656766815633428) (lf 3277119) (lf 3277119))) (node (node (lf 156132597465100) (lf 116555346772008) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823350956087) (lf 1008918475173527628) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 1103486374122078256) (lf 6510338129) (lf 6510338129)) (node (lf 3473779) (lf 8191102056431446442020) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 105561169854475) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1008900881376870444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712265) (lf 1130480481410842632) (lf 1712265) (lf 1712265)) (node (lf 8523800679) (lf 6789068426640514777096) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 6862963500321660567580) (lf 647179) (lf 647179)) (node (lf 11215908654132681342992) (lf 837769594705231926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 1103478675661520916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3375389) (lf 7674521151578461880332) (lf 3375389) (lf 3375389))) (node (node (lf 810733704834072708) (lf 954857684640038952) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 102261695758394) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1103490771363348516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440973) (lf 6051225692985136201750) (lf 3440973) (lf 3440973))) (node (node (lf 12886179984) (lf 123153758814248) (lf 12886179984) (lf 12886179984)) (node (lf 105015844192430) (lf 116556688998484) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603336999258325028) (lf 1103486374658949176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 85771235426332) (lf 8781532974780047196196) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 11074183301) (lf 117654589980683) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 819754096281436212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 927853687049044106) (lf 1130504670667014152) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523604031) (lf 6789140484234552836104) (lf 8523604031) (lf 8523604031))) (node (node (lf 1187857) (lf 819740902141902876) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 963870382929657910) (lf 12282405043) (lf 12282405043)) (node (lf 1712273) (lf 1103472078725873686) (lf 1712273) (lf 1712273)) (node (lf 3162411) (lf 8191093036038052151308) (lf 3162411) (lf 3162411))) (node (node (lf 117659959222406) (lf 98964502642728) (lf 117659959222406) (lf 117659959222406)) (node (lf 66524816023605) (lf 963875881427320896) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622509781) (lf 1103483074916057126) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424599) (lf 7010555464011580047382) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 8264952087519248678956) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 117654858448982) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 1130511271360757822) (lf 15906480301) (lf 15906480301)) (node (lf 9329000488) (lf 7674674288259443916838) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1138699) (lf 123153356161035) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 918833288486420532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1103463281961631756) (lf 130305886871693) (lf 130305886871693)) (node (lf 3318163) (lf 7969786148149640167432) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 954848889621086236) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 100064014827574) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522516036) (lf 1130517865746268182) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3473717) (lf 7674737324360576057356) (lf 3473717) (lf 3473717))) (node (node (lf 50029859659795) (lf 102263037575208) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576115755) (lf 105561572819008) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3539301) (lf 6789140494130157486106) (lf 3539301) (lf 3539301))) (node (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 14295867589) (lf 117656200872022) (lf 14295867589) (lf 14295867589)) (node (lf 1712305) (lf 1103500669115629636) (lf 1712305) (lf 1712305)) (node (lf 864790088797028359) (lf 7969885249331675054128) (lf 864790088797028359) (lf 864790088797028359)))))) (node (node (node (node (node (lf 286725) (lf 98965375615028) (lf 7674755362948341383224) (lf 286725)) (node (lf 88859811120685952352403462) (lf 864785693300752428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883331) (lf 8053882970) (lf 56630687883331) (lf 56630687883331)) (node (lf 811091) (lf 1103496271203270726) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 9329115236) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 954862083894837300) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 1130493675819008012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3211529) (lf 7969849198544423469064) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 963856088204754972) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319124) (lf 864793390150582330) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (node (lf 3424567) (lf 8781623033578455236620) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957989897477251082) (lf 105560230330408) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 954875279242330188) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424395685918) (lf 1130507971483648042) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391851) (lf 6494019610548032061466) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204359) (lf 102263910252602) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 8265105209906579554348) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1777863) (lf 123153759010912) (lf 1777863) (lf 1777863)) (node (lf 1859795) (lf 1103503968992739416) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 9329164408) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 98964503035956) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1130534357749841932) (lf 14966989007) (lf 14966989007)) (node (lf 3211543) (lf 7969660049559096819724) (lf 3211543) (lf 3211543))) (node (node (lf 3556941829) (lf 85769021341724) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 963872583295090746) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1130494776941264932) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195205) (lf 8781388850795878055956) (lf 3195205) (lf 3195205))) (node (node (lf 86321998758028) (lf 117654858416168) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251527134608856825886) (lf 112158239965260) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101272273) (lf 1130512369932877872) (lf 15101272273) (lf 15101272273)) (node (lf 3408249) (lf 6789194542823244169252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 112159246712908) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 94566456524844) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 1103466580228128776) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986667575) (lf 6272568599774962565128) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 774704904525938716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 864791192066850870) (lf 12953460911) (lf 12953460911)) (node (lf 14027448525) (lf 1130507970007253012) (lf 14027448525) (lf 14027448525)) (node (lf 3522845) (lf 6493947545257412608012) (lf 3522845) (lf 3522845))) (node (node (lf 954862087519248516) (lf 94565113888808) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339772813353) (lf 102263038083130) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1130517866685792292) (lf 1777753) (lf 1777753)) (node (lf 3244369) (lf 6272631657866327261206) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 7114375208) (lf 2617548835) (lf 2617548835)) (node (lf 12953575609) (lf 116556286427220) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219110) (lf 1130512370469748792) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85771236130844) (lf 8781587017975575740452) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 319495) (lf 9060532314) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 837768495193604148) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 1040449) (lf 6494001586253917896712) (lf 1040449) (lf 1040449))) (node (node (lf 5435957257) (lf 837755301054070812) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 100064014581814) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 1103478675795738646) (lf 5704933395) (lf 5704933395)) (node (lf 3391789) (lf 6789167508031340363788) (lf 3391789) (lf 3391789))) (node (node (lf 5972877321) (lf 1008906378532012072) (lf 5972877321) (lf 5972877321)) (node (lf 66524816023593) (lf 105561170067520) (lf 66524816023593) (lf 66524816023593)) (node (lf 52232909905947) (lf 1130511269750145062) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490139) (lf 7674701301061115166742) (lf 3490139) (lf 3490139))) (node (node (lf 55528894308389) (lf 8264961094718503436332) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235375299) (lf 1008923971389489238) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 1130517868430622782) (lf 69826438291535) (lf 69826438291535)) (node (lf 8456044555) (lf 6789194546121779052586) (lf 8456044555) (lf 8456044555))))) (node (node (node (node (lf 286731) (lf 837769595577647158) (lf 7969885257028256448574) (lf 286731)) (node (lf 100067236438150) (lf 918828888023990316) (lf 100067236438150) (lf 100067236438150)) (node (lf 12027736550504854511622) (lf 8456552538) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2023669) (lf 1130525565549002822) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 9060679782) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 963869282344288308) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1103478675124649996) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 963856090620674076) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 918836584605384762) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 1130500273828397082) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3440955) (lf 6789077440436839301140) (lf 3440955) (lf 3440955))) (node (node (lf 102265051635850) (lf 1008918473160097832) (lf 102265051635850) (lf 102265051635850)) (node (lf 1126004372998078618) (lf 963882477154910284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034212566) (lf 1130517867088445482) (lf 15034212566) (lf 15034212566)) (node (lf 3539307) (lf 6272640672762163413028) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335435) (lf 102263910383674) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 963864886713696300) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712325) (lf 8456585316) (lf 1712325) (lf 1712325)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 954848888546983964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 98964503085108) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 1130488178797658132) (lf 16040714443) (lf 16040714443)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231))) (node (node (lf 99516339626131) (lf 85770363551772) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 102262635184186) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 1130500274499485732) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227975) (lf 7305739396888977145876) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 6845841448) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 8265105231896812109908) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 1130517867491098672) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 963886877550231636) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 94566053920812) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 1693419988264353848) (lf 7969669054559328321544) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1695889) (lf 7527082315773431414812) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 7896161326730020814902) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 1103496267847827476) (lf 15101206735) (lf 15101206735)) (node (lf 3211559) (lf 8191048000041778364428) (lf 3211559) (lf 3211559))) (node (node (lf 5838725143) (lf 864790088797028392) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 918839885153534016) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769431) (lf 1130525563267301412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391829) (lf 7969732112650693017622) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 8456585256) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 116556689096788) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1103500668310323256) (lf 58830516477995) (lf 58830516477995)) (node (lf 100059182333963) (lf 7453277330577507614758) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 1368199) (lf 9329115226) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 864790090541957172) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162371) (lf 7969741112153366380552) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 864776898415689756) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 100062672486454) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103486372377247766) (lf 14295916691) (lf 14295916691)) (node (lf 3211569) (lf 7674638245168773726220) (lf 3211569) (lf 3211569))) (node (node (lf 5973155861) (lf 864793387331960872) (lf 5973155861) (lf 5973155861)) (node (lf 105565532897460) (lf 1008911877701107776) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224209946) (lf 1130514568285077542) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342687) (lf 7674728322658879438870) (lf 3342687) (lf 3342687))) (node (node (lf 99517413499013) (lf 7527109346167288709164) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 117654858530902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958125) (lf 1130534361105285182) (lf 1958125) (lf 1958125)) (node (lf 837764098019508268) (lf 7674674290458467172394) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 548899) (lf 100064887128118) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 7896161321232462676012) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583311200390) (lf 123152416669792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 9060679786) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 963869284760207412) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1130507969470382092) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 85770363420700) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 918836587021303866) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1130511268944838682) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162431) (lf 8781325800401094754324) (lf 3162431) (lf 3162431))) (node (node (lf 15944730714125) (lf 963886874261880872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 112158642487372) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (node (lf 3359091) (lf 7231871364596804927524) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 102263642112058) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 94566053789740) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613961) (lf 8456700006) (lf 1613961) (lf 1613961)) (node (lf 8121147495) (lf 6789032397843495747592) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 85769960357916) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 837769593094619190) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 1130494775867523092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277083) (lf 7010438364923710062604) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 837764092583575592) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1008908579568877626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1130507971080994852) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195211) (lf 7674755343157132083220) (lf 3195211) (lf 3195211))) (node (node (lf 15100780689) (lf 123152013983784) (lf 15100780689) (lf 15100780689)) (node (lf 105565935583414) (lf 1008922871206723668) (lf 105565935583414) (lf 105565935583414)) (node (lf 15235301538) (lf 1130525564072607792) (lf 15235301538) (lf 15235301538)) (node (lf 3383707) (lf 7969822192339821985828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 116556286296075) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 1103478674856214536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16779215084) (lf 6125057697579801018376) (lf 16779215084) (lf 16779215084))) (node (node (lf 1695879) (lf 810733701947621404) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 954863185017077814) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1130525562193559572) (lf 14027432081) (lf 14027432081)) (node (lf 3326247) (lf 7231862344203410636812) (lf 3326247) (lf 3326247))) (node (node (lf 100065692762246) (lf 1008905279020367912) (lf 100065692762246) (lf 100065692762246)) (node (lf 8120639543) (lf 954868680830386240) (lf 8120639543) (lf 8120639543)) (node (lf 6510288981) (lf 1130496976098770982) (lf 6510288981) (lf 6510288981)) (node (lf 3539285) (lf 7969741119849947774998) (lf 3539285) (lf 3539285))) (node (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1008923970718351446) (lf 13356277955) (lf 13356277955)) (node (lf 1630361895557480490) (lf 1103512762938409016) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 123154631229480) (lf 7231952430489609371686) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 2751602697) (lf 123154631262304) (lf 2751602697) (lf 2751602697)) (node (lf 792728653582860428) (lf 864790092555223092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 1130525561388253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227907) (lf 7969759126551875895304) (lf 3227907) (lf 3227907))) (node (node (lf 1450129) (lf 918820093944234012) (lf 1450129) (lf 1450129)) (node (lf 11363446580124630417428) (lf 100064014680118) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 1103492969447112726) (lf 1744981) (lf 1744981)) (node (lf 3375413) (lf 7674674273965792755724) (lf 3375413) (lf 3375413))) (node (node (lf 32437673631771) (lf 102261426962472) (lf 32437673631771) (lf 32437673631771)) (node (lf 12886417590) (lf 105561572802624) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701915) (lf 1130522264866586662) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424613) (lf 8781623039076013375510) (lf 3424613) (lf 3424613))) (node (node (lf 98967120789636) (lf 837764095804915756) (lf 98967120789636) (lf 98967120789636)) (node (lf 13758931139) (lf 117656200724566) (lf 13758931139) (lf 13758931139)) (node (lf 16040730801) (lf 1130514570298343492) (lf 16040730801) (lf 16040730801)) (node (lf 94567329103916) (lf 7969822198936891752496) (lf 94567329103916) (lf 94567329103916))))) (node (node (node (node (lf 1204357) (lf 100064618856502) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 954857685848326188) (lf 31339370061861) (lf 31339370061861)) (node (lf 13356277897) (lf 123153356210272) (lf 13356277897) (lf 13356277897)) (node (lf 2023603) (lf 1130522267685158992) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098442) (lf 8456585227) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 1008905279289163828) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1103492968776024076) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 1946329107) (lf 85768752889884) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 954865384040333370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1130522264061280282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309887) (lf 6789140490831622602772) (lf 3309887) (lf 3309887))) (node (node (lf 10537361557) (lf 116556286296104) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 112158239916108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288977) (lf 1130507971886301232) (lf 6510288977) (lf 6510288977)) (node (lf 3506547) (lf 6494019616045590200356) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 105562445381696) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1008900882584829996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777801) (lf 1103463281693196296) (lf 1777801) (lf 1777801)) (node (lf 8523800663) (lf 7010429355525432049672) (lf 8523800663) (lf 8523800663))) (node (node (lf 253959) (lf 7527046286976412385308) (lf 253959) (lf 253959)) (node (lf 11215908654132681310224) (lf 7527136373262611120182) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513254010252525584) (lf 1130500273425743892) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3391773) (lf 8191029985643268849676) (lf 3391773) (lf 3391773))) (node (node (lf 954848892909928580) (lf 963864884028997672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 102262635282490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1130512369127571492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457357) (lf 6272586621870053474326) (lf 3457357) (lf 3457357))) (node (node (lf 15033663632) (lf 6845923368) (lf 15033663632) (lf 15033663632)) (node (lf 1581121) (lf 1008922871475208276) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 1130507972423172152) (lf 195719848296484) (lf 195719848296484)) (node (lf 810733704162213916) (lf 7674737337554715590692) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13221666949) (lf 117656804851798) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 819754096684089396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 927853687049044106) (lf 1103486371437723656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438225983) (lf 7010501413119470108680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 819740902544556060) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 963870383869182006) (lf 12550840499) (lf 12550840499)) (node (lf 15101206673) (lf 1130493676490096662) (lf 15101206673) (lf 15101206673)) (node (lf 3195179) (lf 8781388846397831544844) (lf 3195179) (lf 3195179))) (node (node (lf 1543675913) (lf 837769590141796392) (lf 1543675913) (lf 1543675913)) (node (lf 3825639465) (lf 963875881829974080) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 1130504672680280102) (lf 14564384981) (lf 14564384981)) (node (lf 3359067) (lf 7010591492808599076886) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 810742498980167724) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 117655797973078) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 1103490773108179006) (lf 1957999) (lf 1957999)) (node (lf 9060679720) (lf 7969822193439333613606) (lf 9060679720) (lf 9060679720)))) (node (node (node (lf 106507) (lf 123154363039840) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 7896161325630509187124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1130484879725854732) (lf 114912724033677) (lf 114912724033677)) (node (lf 3350935) (lf 8781442887394336833544) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 954848889755303964) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 7527136375461634375738) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522515988) (lf 1103500666028621846) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3506485) (lf 7969885229540465754124) (lf 3506485) (lf 3506485))) (node (node (lf 50031738740763) (lf 918839882200645672) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 105561170198592) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451359) (lf 1103478677137915946) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359079) (lf 7010501423015074758682) (lf 3359079) (lf 3359079))) (node (node (lf 56628540153895) (lf 7822284272944942678060) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758931077) (lf 123152013983834) (lf 13758931077) (lf 13758931077)) (node (lf 130857723101360) (lf 1103503967650562116) (lf 130857723101360) (lf 130857723101360)) (node (lf 954862086377865268) (lf 8781623053369664536624) (lf 954862086377865268) (lf 954862086377865268)))))) (node (node (node (node (node (lf 548869) (lf 98965107228724) (lf 7969903268128231079992) (lf 548869)) (node (lf 819750800901554310) (lf 864785693569187884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027664488512300269574) (lf 8456536154) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 811059) (lf 1130517868967493702) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 9060728932) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 954862084163272756) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1130494775330652172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 963856088875843612) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 864793391090106426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070630109380) (lf 1130493676758532122) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522871) (lf 6051207677487115059220) (lf 3522871) (lf 3522871))) (node (node (lf 85232590957989897410068490) (lf 105561169854504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 954875279644983372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 1130511270018580522) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3441003) (lf 7010528444612839030810) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335431) (lf 102263641915450) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 963864884968865836) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14564253833) (lf 8053899364) (lf 14564253833) (lf 14564253833)) (node (lf 1859763) (lf 1103512765085892696) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 774704900767809564) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 98964100399156) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103464382010146836) (lf 16040730831) (lf 16040730831)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 5704687637) (lf 85769960865820) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091735) (lf 1008908577555562554) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1103475378200330276) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227973) (lf 6789149498030877360148) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 117655797940264) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 112158642618444) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709958062288) (lf 1103492971191943216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3449251) (lf 7010555471708161441828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 112159515148364) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 94565114363948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829040083011) (lf 1130488177992351752) (lf 58829040083011) (lf 58829040083011)) (node (lf 16577650871) (lf 6789077433839769534472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 774704905868115996) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 864791192469504054) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 1103489670777962516) (lf 14027448525) (lf 14027448525)) (node (lf 3178789) (lf 6789095450437302304780) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 94566053412904) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 918839883140268096) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1103500666968145956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293521) (lf 6493992586751244533782) (lf 3293521) (lf 3293521))) (node (node (lf 2885984291) (lf 8053899304) (lf 2885984291) (lf 2885984291)) (node (lf 12953575601) (lf 116556689080404) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 1130514569493037112) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 94560953106439) (lf 6494019617145101828134) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 581639) (lf 9329000538) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 7527136372163099492404) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1103492968507588616) (lf 44535388921925) (lf 44535388921925)) (node (lf 991329) (lf 6789149491433807593480) (lf 991329) (lf 991329))) (node (node (lf 5436219409) (lf 7822284264148849655836) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1008906379203444790) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941))) (node (node (lf 5973155863) (lf 100062269456424) (lf 5973155863) (lf 5973155863)) (node (lf 8120705081) (lf 105561572720704) (lf 8120705081) (lf 8120705081)) (node (lf 52232909840411) (lf 1103490771497566246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277151) (lf 7969849206241004863510) (lf 3277151) (lf 3277151))) (node (node (lf 55528894341157) (lf 819749697295401004) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1008923972329013334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 1103500668712976446) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9329164328) (lf 7969786166841337839658) (lf 9329164328) (lf 9329164328))))) (node (node (node (node (lf 548875) (lf 1008906381418037302) (lf 8191246185913173721150) (lf 548875)) (node (lf 819750800901554310) (lf 918828888695078956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 8053932122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 1130534361642156102) (lf 2056437) (lf 2056437))) (node (node (lf 24740152582149) (lf 9329115238) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130500272888872972) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 85768618590236) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 918836585410691130) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1103483074110750746) (lf 1761367) (lf 1761367)) (node (lf 3473723) (lf 7010438369321756573716) (lf 3473723) (lf 3473723))) (node (node (lf 837755303000948874) (lf 112157300195368) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126004372998013082) (lf 963882478497087564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15034212558) (lf 1103500667370799146) (lf 15034212558) (lf 15034212558)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 102263642062906) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 94564711612460) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027366537) (lf 8456700004) (lf 14027366537) (lf 14027366537)) (node (lf 2007221) (lf 6051162634893771505672) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980976582794) (lf 963856087935942684) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 98964503199796) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 1103472078591655956) (lf 14966972615) (lf 14966972615)) (node (lf 3522841) (lf 6272568601973985820684) (lf 3522841) (lf 3522841))) (node (node (lf 117108525670547) (lf 85770363666460) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 102263037837370) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1103483074781839396) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260743) (lf 7674674278363839266836) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 7114276904) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 963886875201421396) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 1103500667773452336) (lf 7181492323) (lf 7181492323)) (node (lf 3219847) (lf 7231952429390097743908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 1008922874092453972) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 94566456573996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056379) (lf 8781325793804024987656) (lf 2056379) (lf 2056379))) (node (node (lf 1433739) (lf 7822230220953321111580) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 954863183406465078) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 1130517865612050452) (lf 15101206733) (lf 15101206733)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943))) (node (node (lf 5838921751) (lf 918833285130780712) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 918839885556187200) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288983) (lf 1103512761596231716) (lf 6510288983) (lf 6510288983)) (node (lf 3424597) (lf 8191093041535610290198) (lf 3424597) (lf 3424597))) (node (node (lf 12013838499) (lf 8456699944) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 116556286476372) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1130522266074546232) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100064886702120) (lf 7969786164642314584102) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1630343) (lf 8456454151) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 8265006135112823734324) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495239061920104516) (lf 1103500665089097736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3187075) (lf 8781397851398063046664) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 864776898818342940) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 100063612010550) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1130507970141470742) (lf 14430134467) (lf 14430134467)) (node (lf 3244337) (lf 7969786150348663422988) (lf 3244337) (lf 3244337))) (node (node (lf 5973155849) (lf 963872580610506792) (lf 5973155849) (lf 5973155849)) (node (lf 105565532897460) (lf 1008911878103760960) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558295504352788506) (lf 1103496269055787046) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 7896044227642150830124) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042021381) (lf 117655798054998) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040960177) (lf 1103490773510832196) (lf 16040960177) (lf 16040960177)) (node (lf 94567328989228) (lf 7969822195638356869162) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618807350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 954857685043019820) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027382981) (lf 123153356193888) (lf 14027382981) (lf 14027382981)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 8053932043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1008905279020679220) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103489670241091596) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 1008892085149630492) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 954865381624414266) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 1130512368456482842) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211583) (lf 6051225691885624573972) (lf 3211583) (lf 3211583))) (node (node (lf 156132597514260) (lf 1008922871206674472) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356244535) (lf 1008918473428697164) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 1103483075587145776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391859) (lf 7453232293481722200100) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 102263910547514) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 94566456442924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777873) (lf 8456700010) (lf 1777873) (lf 1777873)) (node (lf 8121147479) (lf 7969624018563054534664) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 85770363011100) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 837769593363054646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 1103475377126588436) (lf 1712209) (lf 1712209)) (node (lf 3293467) (lf 7231799293808627335180) (lf 3293467) (lf 3293467))) (node (node (lf 117110136348821) (lf 864785690750451752) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 102262635266106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 1103489671851704356) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260747) (lf 7969903248337021779988) (lf 3260747) (lf 3260747))) (node (node (lf 15101075613) (lf 123152416636968) (lf 15101075613) (lf 15101075613)) (node (lf 105565935583406) (lf 116554944168020) (lf 105565935583406) (lf 105565935583406)) (node (lf 195719848542276) (lf 1103512762401538096) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441023) (lf 7674728330355460833316) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 116557561659476) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523735135) (lf 6272631650169745866760) (lf 8523735135) (lf 8523735135))) (node (node (lf 1695919) (lf 810733702887145500) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 1843409) (lf 1130534358286712852) (lf 1843409) (lf 1843409)) (node (lf 3408169) (lf 7674584201973245181964) (lf 3408169) (lf 3408169))) (node (node (lf 117657878806662) (lf 98962757812264) (lf 117657878806662) (lf 117657878806662)) (node (lf 35737953542185) (lf 954868682172563520) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 1103478676869480486) (lf 8120901717) (lf 8120901717)) (node (lf 3359063) (lf 6494019608349008805910) (lf 3359063) (lf 3359063))) (node (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 117654455795798) (lf 13624713411) (lf 13624713411)) (node (lf 1941709) (lf 1130534360702631992) (lf 1941709) (lf 1941709)) (node (lf 9328951336) (lf 7305739406784581795878) (lf 9328951336) (lf 9328951336)))) (node (node (node (lf 9740061023700435124228) (lf 123154631311456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 864790092957876276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 1103512759717183496) (lf 114912724082829) (lf 114912724082829)) (node (lf 3252619) (lf 6789194527430081380360) (lf 3252619) (lf 3252619))) (node (node (lf 1712273) (lf 918820094346887196) (lf 1712273) (lf 1712273)) (node (lf 1387137825643986964) (lf 100063612059702) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972369477) (lf 1130514567211335702) (lf 48933972369477) (lf 48933972369477)) (node (lf 3391797) (lf 7969822179145682452492) (lf 3391797) (lf 3391797))) (node (node (lf 50029725442067) (lf 102261695397928) (lf 50029725442067) (lf 50029725442067)) (node (lf 12886417588) (lf 105560230641728) (lf 12886417588) (lf 12886417588)) (node (lf 69825498701911) (lf 1103503965637296166) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457381) (lf 6272631660065350516762) (lf 3457381) (lf 3457381))) (node (node (lf 810742502000967812) (lf 837764096744439852) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295802051) (lf 117655798104150) (lf 14295802051) (lf 14295802051)) (node (lf 1941713) (lf 1103496271069052996) (lf 1941713) (lf 1941713)) (node (lf 94567060717612) (lf 8781478938181588418608) (lf 94567060717612) (lf 94567060717612))))) (node (node (node (node (lf 1335429) (lf 100064887291958) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 954857687056285740) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335815) (lf 123153758863456) (lf 14564335815) (lf 14564335815)) (node (lf 2056419) (lf 1103503968455868496) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 9329164394) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1008905280631341108) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 7305577262904345001996) (lf 3293455) (lf 3293455))) (node (node (lf 1946329093) (lf 85769021325340) (lf 1946329093) (lf 1946329093)) (node (lf 93696104703966975552176150) (lf 963872580879171642) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1130525562596212762) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 116556688949288) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705583) (lf 112158642569292) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 1103489672657010736) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539315) (lf 6789167521225479897124) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483101701) (lf 105562176995392) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 1008900882987483180) (lf 96218878664867) (lf 96218878664867)) (node (lf 972891882010476680) (lf 1130484879457419272) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8523800631) (lf 7969660047360073564168) (lf 8523800631) (lf 8523800631))) (node (node (lf 385031) (lf 7822194192156302082076) (lf 385031) (lf 385031)) (node (lf 11215908654132547092496) (lf 864791190053584950) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396644407632502292496) (lf 1103483073708097556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3440925) (lf 6051225687487578062860) (lf 3440925) (lf 3440925))) (node (node (lf 954862087519248530) (lf 94564040146984) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 102263037935674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1103492970386636836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490125) (lf 6789095455934860443670) (lf 3490125) (lf 3490125))) (node (node (lf 15033958556) (lf 7114358824) (lf 15033958556) (lf 15033958556)) (node (lf 35738356228145) (lf 1008922872817385556) (lf 35738356228145) (lf 35738356228145)) (node (lf 56631493189671) (lf 1103489673193881656) (lf 56631493189671) (lf 56631493189671)) (node (lf 954848892238331932) (lf 8781541981979301953572) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221798021) (lf 117656804900950) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 7822257255745224917044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263389532298) (lf 1130507969201946632) (lf 113263389532298) (lf 113263389532298)) (node (lf 14093884494345342271550) (lf 7453223270889304653832) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 963870384271835190) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1103473178237517846) (lf 1728595) (lf 1728595)) (node (lf 3244331) (lf 6789149493632830849036) (lf 3244331) (lf 3244331))) (node (node (lf 3825393685) (lf 864791188308672552) (lf 3825393685) (lf 3825393685)) (node (lf 66524279119913) (lf 105559827890240) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272279) (lf 1103486373450989606) (lf 15101272279) (lf 15101272279)) (node (lf 3391835) (lf 7453313350578433622038) (lf 3391835) (lf 3391835))) (node (node (lf 55528088969251) (lf 810742499382820908) (lf 55528088969251) (lf 55528088969251)) (node (lf 14161600707) (lf 117656200626262) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 1130512370872401982) (lf 69826438324327) (lf 69826438324327)) (node (lf 8053391371) (lf 8191183122324250886182) (lf 8053391371) (lf 8053391371)))) (node (node (node (lf 221195) (lf 123154631475296) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 954862083089530932) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130485979237498892) (lf 130305886822541) (lf 130305886822541)) (node (lf 3547567) (lf 7453313342881852227592) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 954848890023739420) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 864793389076840506) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1130522263792844822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522869) (lf 7969903243938975268876) (lf 3522869) (lf 3522869))) (node (node (lf 50031738707987) (lf 954868679756480552) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 105561572851776) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 1130500274902138922) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408231) (lf 7969732114849716273178) (lf 3408231) (lf 3408231))) (node (node (lf 88858040197222780681601030) (lf 864785692495446060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295801989) (lf 123152148201562) (lf 14295801989) (lf 14295801989)) (node (lf 974947) (lf 1130525565414785092) (lf 974947) (lf 974947)) (node (lf 1008905281906409524) (lf 7453367412465659838520) (lf 1008905281906409524) (lf 1008905281906409524)))))))
set_option maxRecDepth 524288 in
private def p42690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef41d783c51bae437c111910701b219bc24586cb218a43240d38d7b06623412884c19f21c5441e11180e30dd60adc1de81bb0346441a85cd0ff017a09b46dc910518f2038c03082671b2a0a04128864f076a42e41dd83bd078a0a8c6eb8d7b0446072415b86eb0cde1b2c0ff83131a0a0554083910782d2335a882d0ff00ae01a487b8078a2070adc82981fea2031eb436550ff817a43f687490f8a1f71ebc35850f98ca2193c13c827d01120a7c4ec50f7817a194432780c701960edc16380eb04f2436613e89d9839a093a05ec6a31b2a02f48748db904aa329407586a31b2a43a46dc80bd04aa329404282531aa2015c4ec90df1bae02a40d18cd700ae05a486c50f58cde1d0425e502f88ca416c23c84771c1e38047118067091e0f3c8788e2b0956163c2c985950a1e40ba879c7ad0e5143c624780670356031434b869b0cde19dc3a0872d097615cc20350ef818a43b635890eb8f5e1a62874c64f21cf0a64872c3c7076d431e863869ea1c7193c870c0870319437e311861700d601b419d90b893b3276486ec64f078a0eda84fc0e900f12766327909f13b1436e0838154a13f032c06786a31b2a02f414c8db904a6354412a8ca500ae02a41938d0500ae068c84f50d980f231e286bc6a90f1e1b4284fccd72072427a86ac7ad0d05427e0ae8c788fd3193c4ec40bd8c9e435c86c80bd06d642e486a83ba817b435c86c83c31b7202f484f864f03e235440f282110fd235ec86a83250775436686b80bd1bae43640f88d51043a0f1c6dc50d99bae02f4311860f06060c1402d81f3039635ec10b821b18f241746dc50d5817a032c86a50d78c9e0edc05e80cb01a6435615182991af636e410c821118f23544869c05100f143460ad84230a7143363da87948d47193c04486a2a19711dc22f504581164112863c1ff214319ec36940bd929202f433289368f93013403c47858f621e1205ed0a1128a193c49a87cb0f92365411a80bca1431f2c3278935127e229c0c690a0a1830c9c0aa49d18da6031433d869e9187193c86347c98c9e1a8e14f824a817b1f1c3e4893f129202f41de83c7036e36e44a090c10aea07e6711812ba05238aa05ec64f017a03040958d21034e34140fc88c3219a0eec375830d066219bc6bd86cb03fe432c0e18d950f9641a20fcc12b1a42069c68290cf1bae01ac84f89d103f205541988d7b0426086c6a88c7900b642a20fcc6230c1e1a8c18281f183e2007c0fc50cf8c9e0c9c4ecc3c507691a8e32786230c1e1a8a4e8c1a71a0a193c311860f003a00c408381f30d47354418481e513b205f44e8412b817a02dc059909f0c9e021c0c68191033a064c0cf801d006203ec0878cd7194a341402180970d1a1a3c348866f0ce619dc33686ed0d4643340f98d5103ca077c095801702c205741f58e2918f210cc70050cd818202cc32788c3076e0ef41e382b71b71432e06080bd219307240ff48c3818202f405b80b30c9e033c06b82a305320a7c8648d7b1b72365471581c90b1e230c1da830d03fe1b2c366866f0ce61bac36e82b7046e432c6908191021e04246828cd702c2168471450cb834e05f468283271bae0d9c51a48c3818202dc05983bd21960adc69086eb0cde1b6c0db823702fa05d446150cb8c9e06dc0c650c98c9e06bc0d58d051a42431e0878190a18b0adc861c0c50dd61eb434b50c181ce0adc375866f0d2e0314246848f217542fe02a80a8a17b126c24b90bb9c1e416c70c50b98c9e034c1dd50b7928e19844a450b58c9e42ce06583baa16301b415190af8396081a856c06d054642ae0e58208a15303c403c50a78c9e42960438190a14712bc2c950a182f2348284fca450cc2290a84ec64f054e0eda383c62d07f6141a33fc67f0e0d42468488708a13707540eb862aa13305e40cb50978f4a1bde3d886f6a12b18bc16d8304a127411c01b47018f6a1c02848c7b50de9423e27184fc863b053c18e47998f32182a3aec6bf0e9f1e9c3a746bb8eba1ed435d508d894a422e07b80d88d031a043ae8568a113016c0f950878ad60e0c388c7650ede1c42842c74b21071ed43ae508181ea0b3a83fc60d0ca941f60bc8386a0f71d2c3abc7b50ead41e609082f2a0ef193c1c6838f05d2092283ac6bf0df31e9c37c42cd859a0b1406c507389ce15aa838c5ed0ca941be01880330b6941b6322854f20d7053c28e5069853e091a833c29d0491419627084faa0c7073c0e68390a0c30e341c88089039a0a7c124505f8a6a14b408c505d80d203cc03c445b87ba116a82dc08b09520f742315059820e04ea82bc13b006207d282ac2b920a71b2c3d686ea8723193c1c85051819a163a38ac7ad0e29413e06681bca09b1cbc3c786a8a0970b74181504981a2035401b5047839e074431550458956118a821c3010275410607881baa07f12cc06c503d821a13ca25fc48d097d40ee07881bca07303c481bc06900f140d6814902ca067041c09e50318c9e2d0a817c40709761ca42a0c7ad0e81116e04584a908b514ee2a0861b0a7540b6634856718e940ae20b853aa04b022c1eb9024a053168c813c4a50b1d409623a84a108b5408e31086130ca940863d287738f621dca80fc6210c2640762ed865489b311242b744c98992136406c47b38f6a1eca80dc1170315406627584ed006d405e0e9829d041d40562b984e70ad1) (q (ReplayFast.packedGroup 6 0x1a6434d86730cee1ac4353818302a2159c28785931b25463635180db01ce038c06f8d8d18a6322c1e2804d010a02b48c5c4cf03811bb635190a7021232e48718193050e44246458043012e1a3c37682b8a313094c64251878c9e188c30b90dd06760eea8c2cd6d0b82380a89fd13f0135460e3d7868ea303430c15c517f9ae2432c643517d861a43228bdcd091a32170482d8d16a2f314a42d351778cc22d028bace0722ce38828b9cc9b22ce328a8b8c5b9219b182c8668770a2df195c608516d80ae02a28b5c7af0db944d689a86cea2d301948a25167895e444282acd6d18d245140719054a2cb031404c91638d2e1eb4346516180b202b28afc085009a02a28aec04d009e06928adc03b0cf601dc1008683002a19bc3948408a197128486551598932127470150f78e6619f6062867d0d4119ee36586d30cde19ec341873121ed455e33b91558d3603128a9c0c50d2e1a6c33786770d061cb487bd0f700ed45463d0872ca29f099c125514d8da61dac398514b80ca019c6b451498956164a8a3c1c3049d45160e48200a19702148655143834606ea89dc3d30a36103a897d0a7053e44b6018824ea247019432781ff2192070c6bf911b853e093a888c5350b25443e24c849d118736a482d8da48f97021c46143e7a0b63832004c3e721f21a8c151806d0c9e44ec0048d8307760cc4671816318a603c43e550d38926127c6c690291b25324e07d8101214e342a3e5c15f00f2013c65c46a59a2e416c68c40098d4a02f41f3913b21f21a8c15186510c9e0edc1dd83310012324c63f87cb0bf91fbe07890d28f97058c21d8c3a80130ef4146808100da194412a80df0012441c3e5893f12921fbc2be8d03211a17f2883cceb00da448c10e80f121a633723f7c94512921f1c2f190c48013037c12a83bd051a02040368063220e05cc0d38009221e088c10e87ef01ee03c4896849318d91fbe12a83bd0102446c06c801b01161fbc2e59110a237069c031848b02be446c89784a32259446e03c804f00a232c2887c06301be09541de828d0102443c88d80d9224f122c895511b8ca203dc2fe510f81161fbc2e58dc6a20f0ef403686230c1e443c68890a721c6067400e8031032606cc182807903de441c698510f81be01b488780090446446c6238d0701e201448934009877a19443e589451292178c00485fd211a4472887c3bd0c46183c85390e3033a0074018819303660c1403c81ef221e441e06f8045220e025c15b913f8d1e1bb63d786ec8d4b02f41f3913b054601b43278c8f07760c3419886a52243194488f46a599ce366414680811b6a127c3528d0d21c6067489046a5835e018c080913f0d4e1a9433b81950d3632f406280db01ba315c8a0c04f00f144fe0d7806302a2146c28981631b4a36c42138c568d4b1a9435386730cee1ac434d8183018a159c06d80e11b5236b489ec08b0942036289dc2a321b944e63d086a6a26f1a9c89ac7a10d350f9e15183e72267072c898c06d041144be031848b0c42185c6328c53225a1284252903518d2150c63a85cb0a362f6a896c287126244ae062869f22530aec378c67b0de1449e6888d0d044601e4623512399d6088c621511fa05217f288ed0ff1a3e06bc66c50ff834e06ac68150f7800e1022004c287056e4314375800900c6019c3378ce319e61b6c82d82392173172c67b504980fe0204685493181ce038c63643e78546021485c806d017a194432786230c42183c13b90f7076e0eec1de832506620c0c07580d92212442c85f811921fe447c498904905de360c6758d991a220a341f350498c46188408c8cbd195232b414383e7834e01fc24580850c42187c03190c501ce038c824815f1b960f9c62d5049810a188430f8c3f199e0f9e02684a1094602b4824847d07cd43fe3288277217e021489185fd098e02b487f8cdd223a34c287fc25319c643fc6c151259a16069c671512399ce3664890c15f197942fe04281a3217d447e3288277010a3374698911d0152068c887511d80aa443e0af8cb0a2170a8c32783bb064a443c026910aa237344410e8d0ca23301b403c51178a36054288ac2a300da0c9410351138f1e1ad2888c07918d1443e151806d0c9e0eec19280eb00f2442e8838d2d1a62088c6255107a20e315c1108d98a20f087c10e8c5aa1ef19441518085217209dc87b50ff82be32e287bc01f010a19442fe80ef09a202b24a1c9451292177c4a150b98c9e441a05ec6510c9e02f487f8085217243dc15190e904ee441e0e9824ea1ef42e46a890ff21ee35ec88382152215441e85c8d511af6071403280bd04a219443279107016603048748db904ee0a7c1dd83b7221b0c341de9102a20f441c8748db8a21731e40269036a20f42e46a88d7b038a43fc04290f7017a0944328864f0c46188430b82ab04ee0a7c12780270062429c690807f220e441407380e31c4631e486e902908720eec06c833b094614e40ab51078c9e0a7c87f8085049e009c87b848b01b1441614180650c9e0314862869b077a19dc1da86cf061a07fa86ad0d50d9542e685c830d21fe02f41368db9220a31e403082671b2a0a0487b82510c9e442c1db81bb0546068c6bd8cd704324324365866f220e375c0ae83271a09442e87f91091a4242e418680bd04da36e48828c7901c601841338d950502020404290f704a2) (ReplayFast.packedGroup 6 0xc243f492068e131c2457c866115ed1c268fe864f05ae1c240ee9209076a485c1a09205234229ca902d21723ee0c0490252098e1247bc90491b9242f482c6de51b98c9e43a41dd82a3242a46e46865215a1d2183c311918d214e44241828031003a43e40f75213a4163572904c3c524121c248f78d1324220f246ce5211810e194432782ab032206348848031004a00740d981ef00f209e462f824f04320a746b052098e120c04904512fa25e3562384c60f0c461c241818375078a483e311860f06060c24689808724051c26384920b86a247ba3afc7b10ebd1c2690582d723de198490783830e121ed437a82f103ca30aa907d1d724170b5c8fe91ef16fe30dc1a9920b155a0e0c38487b50dea0bc4906c1e51859482e44f860f0c4647fc901830924130f14903d1f7240b33148fdd1fb02ba014462f5203a4020f1468952018c9e47428ffc60f0c4634448c68304a3fb193c1de83b523de0d8c1ba8dbca3f7057481c8c5ea3f31a7c06251f79a261f2c67751efa3de27328fac04f215147ce66c918d195147c667587cb1a211d363d8874ca3df19844e551ed85aa0bca8f5c2d50705478e0799140a3c30ef432791e323c240c28f3c64f23cd47a669086512062197488f8d1ea3cf478c58249e78c9e279c4fa51e59a12344c31186170c9e336419f831723c62ada4f3ca4f073a279a8f1d1e3072e0e745bf51e395f20e6456151e187362ada8efc65123bb134c2fe51db85aa0bc28eccde1093237b28eac0870c9e47528ebc6611555475612691d38062429a8e8c1090321473e3338c22a39b2dfc8e5c669186d4726043864f021206840c7512785ae0e741c1510781d642fa05bc0b7216d1f1e68585cb1a3102de15587c70012194405b82170446441c62740b785561f1c00480b71aba086462d82ab0ca2441e21d85fc8f8f02dc15391070f8e47246ae8211043234c48938c5aa393085c10e82231a4a313c893c051224d46e668482171a2140b68168c46a217374c10b8d788f8f1a8c30b8623054e193c1dd80b7220e0cec3e5904923660edc1de8949126a24fc3e385eb091612b425384b30afa43140738e211c22159c68d457d82fa15f468f51078c9e0a9c1dd80b721be1a8c19885eb0412122c25384b30062072c8539049223a42dc32783bb06620aac1db83bd220e442c03191b9043a360c6e5828101ce44aa8dccd29190a351414080e1225546d625380d8a3670a041418d54a22f12cc2c74c9380c6364c6c48c93035e445a4a1c3d3002d02de15580b7128644ba8d5c64f064e0eea8d2c0e922bd463608490a6a313232433088c6a24f01a403c80cd0bd5430603590c0a24b449c2f54a33854e0724882848b0bd502de05b8943854e437205bd1b3016d1bb600e90a881770b548d040b78176193c05b8a33128a27d410c91b702fa311c85386d1806200740f940b7817602dc05980bd0d46433c86e80cf01ae1b448928c5304321bb2368c5cb0da208644a146d1988631a40d38463188e00cc85340bb855602ea2f2c0650d3a1b4406285e504091b6e3d686daa1a719a45055035a36a462464546778b3e14fa339cd8b20b63622337c065050e031434d86770d9e1a5c33786eb0ce502ee89780bb01792d8e044829f0c9e092c127825103864412339c64f2356432205dd1b3219e0a1c32790dd078a032c06780d7053e0ed40dd830d032602ec8c690f9014e442422f867321a6038c4988c53188e40d42e58b63056a26ba869d049237119ce8248d1919ee31a408080e30ce502ee05a80bb0926126424f849d21a6465c8d2866f0d1a471c70890291c2d471e22f919508ca00ec04c518d8c9e0f141da830d21ba0a7c06b80cf00ca0a1c8c6844120b6118c8cc8033214e4124062869b0cee1b3c8e1821918a6465c8e2c1c90b8208128e1c0652192080c2e08d88a31b193c1e283b5061a437414f8065050e46346348d8b01c6086404091c1818a46fe89a90c8a31f1e84367518d8326193c1e283b5061a437414f80d7219e01941438083237e44248c685cb231e46e68dc82191886311c0808672a31f038c4988c47206a26bc1588a328ce7019406291b9226e1a6410c850f0ce6311c2c986b1205a060a8c6cce3192646348c751bf8106064c03282872376031434c869b0ce619dc36e86cf237e338c649918f033a46f28dfc08300ca0a1c0e490c90b96086411c8255187546f66718cb902ba314a8ddc0e301be30ea8dcd04900ca031434d86770d9e43246718c93231e362a8dbc2110432312a8dac25904aa34a28d9c069078a03c40dd8079236345748d7c01d214d469e3d08686a34b019414386970d96031424c849d232e08648a285e10bca27328cbcc6920b63192897d0cf001244bc8d2865119c2465c0d791a6a25f193c03d807f010234248978d54a34b036c0718c4f00d246928cbc00919c2465c05e91a9050e194432790dd078a032c06b83b5061a44dc2878593038235e42898d750b4a17f28d6c5cb1ad946ae18683b5077a0af28d4c499093a35b482d8d68a34f447c6bc513780c6031489b8150a34b038c06f8c4f0f92321a8cbc0fb0202465a8d1c0e70189468617890910705467e3da8708a33b03dc2d281c0a3370f5c244519981c6037c49890cb1875465e8538d08a32b022c82d845f193611dc703519396fa46463308b7ea31f020c8928d0b018a))) (q (ReplayFast.packedGroup 6 0x473e8d38690a39b0dfc11b51c989ce15cc2b551af8ae63062530c64f10211fa603687e890230a641db4225810208da0c6c18d0742204c8e987cb010e188c30b8651214e442401290fd067e279c13c82970411063640987cb2392089466e80870c9e06340ce91ce844b089440980870742193c8d791d303de47340c6819d102229828e6c66104491b660b581651951089640980870742193c0c6819d044a2ab440891cc844b204c85380312212193c5a191c90f96021c8f783a10c46185c17691d1149e347411292150671089616a86230c2e19441a080bb05e20e5437d833f0f2607ec4f386d904f20aac11251d1a14e007401880870c9e06340ce87cb04a207bc66e91cf82ba32c28e4c813010e47bc30786230c9e07748e4818d214e44240ce80310612347455681e1149d472633091ef03ba204c043860f0c46193c0c690a7221206740188309155607845268d1d8ca2193c13e827b15db0a541274a618cca2df24f3c64f14c11c2e3d8870a90571e3c3704813902632b48e48aed1a1a0e848f7822304323444684832919b234748e7850f23de0e845768d0d044634444f38d13043234241948cd9035a0a144098cad043e341c02d830100c20c341bb83bd105647441d387190f421a9c2ae815101f60502415d1ef07422bb468682231a22279c68982191a120ca466c81ad043e341c4098cad00b6072c18081ef04a20a1407180610c9e20ac8f482a5224947462a286611556303c8f686ff0aba1c845e78755211d473e8e78bf70cc22fe28e7d1ef15da34341118d11239e0e8410c8d09065233648e8858d1a3e109428d8d16a3a347bc5768d0d044634444098cad043e341c180837700b606dc2b08144a39f2bb468691ef043234241118d1107420ca4855ccd91a3b059468e4aed902632b4576806923c52bb662390e915da0e84311861721560f2419c50ab95da0e84311861721560a5c8d050ab95da0e843118617215646861e48336a15747bc03583a10652344411090ab1a0d2bb64098cad074247bc8748aed2342188c30b83371a120854683830106ed46861d091ef065234441b1836916f92bb68f78aed21d201cc03a8813195a479414b80f5059e09440e081bb0b2a16942d081930346346c68f8c810922130403e809722db1d2438f869495db43a468e8813195a0e848f786230c2e344c57683371a12479410a828f020e341c180805b0276064c0f881f504a209b413181c31902342c82480dd007608e404b86e30ed61a4a576c3a102de0594688832919b12b9e076826d059d279e19290e913cd23fe04280ed04da45b244dd0e91a19204e44d88ff1a0e204c6238ad180a240e2409c8ff1a0e204c1d091ef150f018408d815d00ea05ac66c8d1d064e0ca46898d09051e086468680f5038206ec2d085a5034a347c68d808504da015c0d88491059e02b414a8465097a412433ec67d0e91296603481a522ba427a47fc60f0236188c0ee830910260ddc44d4813874247bc44d8a59188e23fc68383c91a1a0844684832919b2058440948ff94b2311c1d0811b102223fa530c1d3053a093a47fc8ff207129661d0889b23de057466c83290792279e68482191a1923fe08d860f0c42017c02b850b034a235647f8a870246235247fc121024e23fa44dcd1102d205b46238813887a3472408c60f0c460dac18247099a0619746824207852e081a1d0c3a123421c24530881123c2479c3288813195a1f2c8539109195200c463e8311062e330465a83c9040e0a7465e889b1971204e5308709073a227c40891e123ce47bc32788130f96429c884818d006200740d9807906a2279c1e48c5b02ba47c24f3c9e71886339c10c820b19c1279e328815d062e30ec62b8c4f040e0a74629889b84f209544f3481394c21c241ce91a10c1e188444d8bd10a121574409489b8e1229848f091e7073a048c49681b7102b473c61b48138e122984408815b1136053c66c43a1874220545708af923421c24530881123c2479c8f7864f102632b43e590a7195206340188163036e330457383c90aea32f466a82190b1e32d406b820690271c2453083a1102247848f391ef02ba05a48f883c910263364686821902aa3424018820a902720545708af90c9e1f2c8538ce7031a00c410c81b719c22b9c103857501ae163c68143a194b21c245308af907420e7c40a8ae1102646848f091e70c9e311c61f87cb214e4424621818d01f630ec0db8ae702be15d462d8c750792163c2c68c570916143c06f913694b34684530870923de03c4408860f0c46188403c805100a60c242858aed14b22b440f281271961468632791a115b7021c8e8489b95b60e745fc481191360e7440851a18e1247848f391ef215e33648d091c9988e46e603491f4a343058c68883c91a1a087c68390db86020dca857c06b21b52986327917720611fa614b90ae8e1347bc3278709156e468490587e91a2636f41b683c90c9e29843288d9d2422442469a827d03c227d23f4c7090c9e2adc90591ef07760a8c14c87e92372484c6cc82111a61468638491ef0c1e188c8d08303060a47f48dc8d12a3431c243078623234247248fb8d1323fa33148fd8308a3fb193c4169200a393193c1e183b4a343193c384882d23420c048e492030769472638491ef0ca2193c689920f1b3a4724582827d055e27d28d0c60f0c46) (q (ReplayFast.packedGroup 6 0x112c1d1525b803e082292cc6210ae2185c20185430c9e2cbc592856724af146c67b5255831a494e3e38d20a4a3327c6528567249f172c22b52038516480a926c0350411492e2318d8aa493172c32c8b42a48f0a2c1bf8013002a061c227823ca2a701848a9524584a627e2921d05b1c2d490628d9136a2b3456470784951c3148fe1298d84a47b1a5c062523ba196378291cd209050a361291bc5f31b6948d68248d0b03922742352c49709361a92919d23305220a4c6b052339af60a3c6f643e787ce385a918c251057148be2fd8d8ca45b36146c5865d0ace3032915c5c1081148a62e58b2aa44f1054212853c93a32744100516f8b9645ba912cd8315ce34c2911c5cb1b09488682982bca43f1ec490ec7970c1525761cc895ca43707241bf8251046d48662ca84c0a3d3193c8f4839707362cba57fc64f157e2d9c1ce8afea087016c821521786fe0e8a909d1a70ddd484628785950b19482e6ca8ae71aa1482614582811b39481e2e58e16a4070a4c6ca50bd893e42f289ad135040547a63278ae507322aca6e5c78f0e35370606286970f5a1bac15e444b877a094416741ef9b3a0c5c67340fd8c9e0a641dd40738c1e188c30b864f00ea01cc1b480fd043208542258d311b322b9c6c18dcb019e034c06b8299053636f419b8dd71b8233ac8f8815506fe00c400e8033020e118c1828dc703de172c16091e11609370614481c900c237026e5cae71b060a240e480610c46185c87480f51b7a0cdc8f48ceb1b8305740b28cc11b9e37048c68d109b8306b40408101086210dc2128dc11b9637141e7848f21d7005c06290eb0ce147a6040860f0c46051c03591f102aa06a41bf80310056007408380d9060a122c0f780c504a2479e34f82370dc71dac371444b81fa085410c844b04fe0a3c14489d923ce43a469a51e795ce474e8748d8493b3193c6968d7f01122762225c44b01f932b68f38d2095cf07348e94a878f5a1d04260467d8e5a101a2f2c06b0a4a055a225c215043201cc03a80610c1e188c30b844b21d20f2407a837706ea0cfc0a387cb037607040c985950cfa179454383091a0e068c03f81a9190a2b9c16785f30bf609446a88d45012e124c8fa4ae7853635442fd8d45092647a2543c59506020694656808500ae09b4573807f035202b414d846509a6335c66784930a8117962ca8193061a01d4030860f0c46046c18481a5150e021402b826d15ce01fc0d480ff015a0a5414d846509a6480c6c68e2303920dfc0c086b10d6a1ebc3c787170bca0ea2901c1a900fe130c3a4871f0d421ae406281810926479e1bf8d948cfb165407a83c921d201848fb8d3500fe0c0466281a502d6021402b826d15ce37a4056829b0b4a16842328ded1bca37ac24f84c3035619f2225cd2d089636741e290cf06ee339c180916582ba32f2225c0610c9e0e548b28cbd02d605746d88ce700d61f2c68681a923ce112c04481cd049a093c13380cb034a480a225c7cb1a1a32f4328864f1afe47940e4844b191e06940ca8431086e36842448dad08da237a225ccbd0f96343407f807f010a03ac90381810d661ac435a87a10f5e1e3c33a86990dc2005c062823d079a122c22584631b51481e0358193240706ec0de836b0abe056a8f3c0ff072a193c1bb8373077a0c348f38c8f01d647f48f290970326048c09081bd0ac2297a8f3c1a901fe01fc1ca864f032a425c8f28089039a093412782510542025c6dc868f221e480a84bc1a900fe425a8b2c3950ca20c041b9916523ce09e40f851e780b60c040e681f48e4f1e8439340fd86d201cc03a80610ca2357407e918d1a1248246b09207020e01fc90591e71ab2087c692830100b6410c0d181f103ea47ee0e68278a3cf479c8fd83c901ea03141bb81bb0d2e0c040c981a30f5a3494643868d012e094412b82cf241f0a546aa520b85260a146bd85f31ab1482687490dd054e44ba399c71f0e65481e3118617067e0dcc1ba83010792349410f8d58a3cf481c6b081a9035a479a903d18d1a12069c8678ce0a40b02143278265049547ee8d485f31af5459602a86230c2e0cfc0d1905881fb0da407e8d5ca12f0e8c0c0871d0ed61ada1cfd09723b503f665a815d19c21f2c68490cf1ac206a403f816b1aea01cc03a80610ca2193c07e8c87034a065421884371aca12246b8846d22ca23dc1cf88dea2cb10c42128d651ad211b42479164a3eb458c06240fd996a057467087cb1a12433c6b081a900fe05ac6ba80fd00ea01848fa8d59043e0a1469291fb06ee0dcc1de830d23fa35541bf83a3086e109438e8d711ad21dac24791f8a3fb015c13381cd03dd47ee02b90cf1ac20a1407587cb1a1206a403f91fb04a2099c6aa837f23fa06ec0e081930b4a16840c08d711af21ac424892038f5e480634c80c4a3fb1f2c684807f00d60ef41b5815b0a5214946b48d79093644aa8fdc0eb010a1f2c68490cf1ac206a403f806b0c9e02a4056819308ca47ec0e0836b02aa056c01885290a4a09346b48d791aaa126c876c37f018a43b40c051fb8b2a16942d08d711af212442a0c0c50a8212ea8fac0eb0c1e188c1e4837703820c242ca85a50b422b9c6b88d7904fe12448f4c0c5098215062a0869681fb03fc07e91e79a121f2c67051e59afe0dfc6ce51e38112279a8e9c64f0112098c1265115839644528e8c15d1981) (ReplayFast.packedGroup 6 0x36d46bc8deb043206a4944417b8be2250c70b807f00c23884072848d02f609fc14d82a5054e36d46bc8deb043206a4955417b82f617aa95dc219244148de246806107a610228e0c061081105ee4a18e171c420394030864f01a203342588e0d07a64af46f583bb076e0c341de817b1b26470406090ff23560cc46e98d7921d2086c6da9221a44243228e0c9431c2e0394011807f00c247041409236a383123495d417b8c9e0eec1868e2101ca01fc03089e7049e35e40e181cd1a9a085401f80770d061eb4336801702f6470295ec943019a034424680e5004601fc03081a92516364c14592bb818a1a5c34c87ad0f5e1d0436e84bd08ca11242338469047637fc651916184a24582945c0610c9e279c1278d79039a0a3c9458d4c928717c44a152b780c2126c8ab92b6a573038c06e8c8ea56f01843968408a55f159c0d5807f00c249f46bf86731aaa037401d849b04324a224a1c943054e09fc06b80cf0ace4abc9338de11bca117c2318465079a4a4a957c943054a0a6c13f80d7019e159c0d5807f00c24abc82d845f08c611941eb92b51ae236b47038df90432038c24d804125134a2406252b5835601fc03080e509224ace06290f50d2d4ac610c89d0a55f01847088da91ada039424882192557031434b87ad0dd64a961e082bc928717c42f589432556159c0d5807f0c9e122c25884ad1c0637849528e11077649b4072830d0202146c89b8281254d4aae2b381ab0bd601fc32780d1091612b46f08e111b1603944f3824f1ada07346a0821516c64a9e8748da8928717c44a1529d811644162318029255d43c63278089049e009c94e49438ca24aac4a1828b254e159c0d5802300fe01849368e110202039424880c50d2e1a643d687af0e821ac436e81810bd6384407280d101aa03349489105046d250e2b381ab00fe250c878808b095a00a423152a78ace008c328864f00d64a9c25385f5253a4abc6c58da901ee03640428c9f04f209543f652af81164a8422f529d8ca2193c044824b049e03640e6929ca54f01ac011865121e20a2c95385eb00fe159c70880e50356018424880c50d361e8439686990f5e1b7435886970f5a1d0403580d1019a12c47019291046e44140c080fb00264ab620392a38a1e055a948c1c3039208246b65105832619441289105015202bc02c8480a20b384424886510c9e121464f8095162a15d425d50f18ace06ac03f894325364a4433949439c221244947402382fa05fc88290f10046034c15389431bd5008e68180231bd643740b18dd28047193c1bf89431b26009c011824ea49700a406c50f18be2492c03f86512546022c256845f08c611941e683d709120234956827f054e48ec8789266a55b194495192ab811612b422f846307ae12240149296a547492c2b3910524da378415390dd252b058c6e3524b8ace193c1bf9295004e008c01480d301aa093c925510582fe05f4327806b220a250c6f582a723560eec1988d7925464aa625385eaa547374c10d82a70c9e0eec18680610ca2388407291c1254e385a8e0ce2100fe12349518d9305124702951ce21091a01fc5b1929fa1d236d24a1c07f0ca2193c1bf8d930112279c150824b2536093c6bc8e17038607341478d4d007e250c71084a7253d250e03080e5091a031434c85eb0f5e12c433889431c1944162f8806b252a4a8c93382a70ace05f403f8651220a4a94953c08b095a117c23180d907ae03ac24452a59c2212449525105a54601ac94a856702fa4414932849125363842951c5f102fa159c035929509364a8c03f8651254a022c256845f08c611941e683d709120234953827f054e4a4c91d52a78ca201fc0be856709364a9404584ad08be118c1eb848900d64a5a952c0610c9e378470882a7235603941dd8dc7061a0cc46b682890392086c863d0c701894a8e2f89104a543135406c510580d61944882808b095a117c94d84631b0a0f5c1538489252f03ac06c510580fe193c6c58de11c22022414f89e704960edc8d580e5049e35b41288dc70386086c88282c91b514a562b3837f252a4994150929b252d4a7e06c85f5253b03bc13e529b8c9e4a6604482a1049e00d42568462a52f380c25885eaa52b0dfc0be85f12523126c2b3807f0ca24a3c04584ad08be118c2328035079a0f5c244929101d64a4c06c82a11b194a3e030864f1b16384404489e705420394947529380fe43c607290f0a523193c13f828501b2093c0768d7ea51f093c6b681cd051e4a366a0928b818a085401f92898d36469c03b52878bf636a2942ce2b0a363412941c6210c2e100c2a18d8519c6364c6ca851b0cba2f7a940cca32196388293fcca52196388a92cce191c2e197492c523b9bd6379464a8567247549f66c98c8b1b1a159c8658d8aa4f737ac93cd16f1bc149de6828ded020249d61bf8186a4e733bc67b9247249d481e32e92068d431a8406252718cba49be1d4830d041949261bf864f249149b6681856719ed49ae682849919ed49a68f185eb0ce612646ca5263a406498a933cddf1bd6416c2b38de0a4cb19cc2b38d92a4c736141468dec8e1341243279263165e061c0808708a4c732b41bf8ce31b26197428d8586a49b4934231526188ca117a92fc4650975497610682cf061a0ef41d1444b80c2031434e878f0e361a643d786dd041208340e1830d046e)))) (q (q (ReplayFast.packedGroup 6 0x1a5c34e87ad0f1e1d0438d83a9074a0ef4817529d89424a72817c65d0c9e20d40458651205e117c23180d9253a4abe1eb929381da1222817c65d0c9e416c59f90bd019a128481785c1252635c2817c64f205e35a2949c4c10b2a070293ed27d01ba039493f527d9af60724145808b217a018406286970d321a6c34e87ad0f5e1e843c786830e821b74396871b046e49f46dc92c504aa0f5c652847908c149f682d8e0f011642f48ab86df1c46492e25080f92496118a36fc0610dbd455e3278b3f075240be0fe897a8dbf022c2bc8575080e12ec1e6846508c10276011809d0dbe478c94a8d848dbf008c04e8719217a06ac03f86df205e09fc14f829524ce35846ce85c101c608648a9502f8dbe008c04e871902f64a948179233050e0a448748d58a05f022c327824f006a1184232846309420734125825120b642f40d5807f00c2194406286970f5a1a348174ded9ae217047034719817a37b236fc09d02f6416c01190bd035601fc0308d951aaa36141488719254a455c36f4719804636546aa8291013a3614932817b0116035c14c845f08c611941e69293255d1b7e36786a70522193c1dd830d2386324c10d8ce32356360a04ec17b0116008c85e81ab00fe018432886df01ae09fc22f846308ca00d401083cd07ae02748f1829724ca361c6bf92930082038c93e80c5011a1a5c13c87ad0d1a026c0f99034813b05ec04586df01ae118c01a827f01a6193c38c8295049a0274965c0e301ca4b2695c90cb1b59027612880230c2e05ec82d808b08c60f5c019845f217a06ac03f80610c9e188406286970d3a1eb43c786830e364b1432e92c7096e432c04e83a9061a134c59a8573164a05542a1409d80fe018406286970f5a1a34045845f08ca05e404e91c7190e17048bc52c78ca217f2962c0611af636e470082192587010403b471982f6022c36f80d708c60f3422f846504fe008c9328d9525261c6406e927c8dbf05ec0458023254a1b7c03692bd0942493295ed1e31b1a42f403f81ab00c2480c06286970f5a1d04036808b041200d4953c46108ca12f2952c08b0c9e036c07180dd01ca49f4127802701b212846d6920519411b7e0118395246605ec82d808b217a06ac03f80610ca2193c06286970f5a1a3436f87190496093c1288035039a118c23084a108ca40be2fe9205205e4a1e01d809aa05f321c64d8c850b8208548a947198cba008c85e807f03560e549198061018a1a7c3b5879124ca35542f4c5c10bd11b7e045807f0c9e3654125824f04a200d40e684611aa21194817803f013632920bdc567004642f40d5807f1c321b7c0bd8d8b0e3237841518299254a4b0a38cc56702f6362c36f827f0046386485e81ab00fe01841bf865d0e320a5c6d480e3018a1a743c7871b07820e9238cc0230ace386432e817b1b160dfc36f827f01a642f40d5807f00c235b44a181c9250e031438c830d062e49b40ad81550a52041c70a816b19951c6603083a90e321e84367807503fd4a1e2b38d6d0cba0dfc0d5869d0f1e1c6c3b383a9074a0c3418b926d0cd6161492cc50f02b505ee01190bd00fe06ac36f827f00c2159c14a8da901c6033c4f38e19053e378432e817b22f210848c25179818a1a7c3b587910bd11b7e0bd80230ace386485e81ab00fe018436f8d8b051a49649438de1254a031434d869d0f421e3c367871b252a45e2952c0e3254d4a1e6c5864f06fe197441b88352115496601185671c321b7c6c5828d02f642f40d5807f00c2496406280e3250d496601185671c321b7c6c5828d02f6193c34d87a10d9e49646f083bb076e0c346ff92951ad9496634e878f0e36128c70180cd01aa386414681ab0c2e18841bf865d07520e9492c830d077a056c0e085a50a71250e70c864f25791b7e01185671c3242f40d5807f1286038c06e8da9240a327a0bdc0230ace386485e81ab00fe018470880e502f609fc062869d0f1e1c6c9528d8b0dbe37841518299258735b46d492c1843219ba36fc0cb01a6194436f82970bf91b7e2b38e190cba0dfc32786df257b461459f52a5a17a01fc0d58e1101ca018413f80c50d2e1eb437580cf053e279c14a8de1251b35b46d48219254905ee2b38e1101ca008c70c90bd035601fc030817b1286362c14680c50d361a743d0878f0d9e1c6c8bc806d251a378494ad0e900114a3670c86510c9e0dfc32e883701b203d42fe5179851a193c6b691791bc20eec1db830d1bfd45e614681ab0c9e0dfc32e8837106a0e9406c80f5078236a24a1c0610c9e02244f3824f1ada0734148928c82f7159c70880e50046386485e81ab00fe018432780d5019a12d4201817b1b160a34062869b0d3a1e843c786cf0e36250c93383bb076e0c346ff8d6d06620c9494a926c9bff0184864821b0432371c1e18da89287159c70c828d03560dfc32e83a9061a083436fc37f03560a3432e83a9061a0e941de85671ada0c5c936815b22f207020bdc0d501a2008c2b38e19217a06ac03f80610c9e279c1278d6d0062070c0e682911a82031410a869b0f421b3c0ff830d02aa0eec93683171bc1008e03f80610046250c0bd808b20b612b494d84631c1a364c1eb8dff00824af471090cb1946037495f827f05360a946da8d7904aa072410c823700ee469c36f52bf811612b488252bd80fe0184072848f0bd609fc14d82a5054e) (q (ReplayFast.packedGroup 6 0x4ac20bdc08900fe018406280230c9e0a5457386df0496093c1288027038605ec95285e91c054a96257929d81ea03622f4c6990f5e19c434b87ad0d1a01fc0308d3d193600fc2f4417b80fe018406286990f5e19c434b87ad0d1a4a7401f929f1ada321c1e9817aa53f01842e0821513a14a7634c87af0ce21a5c3d6868d00fe01846a08c8507a600ec0bdc17b012d4a06149807f03520184062869b0f421cb46c58d55253a36248b384af2502338a94ec06107a6170420792370a1e363494ac4a50b25453e01188271c32453c246928fa052388a8a7cd950112279c6bd8395246606a403f8061018a1a5c34d87ad0f421a0c396920b1b7208648a78e0f22ce12bc68292818b26040418b927d8a1e44da8a7c3d301120184327840700ee143c01d803f0b2632946a880d7229d482e34d87a10d9e365404489e71af60e5491980610c9e482c14a8215038a093c0ff802700620c3418b81551a09209e259882724cf0a942f548278966164c2f990cf104e499c8b3852312ea49c66c8816519c5499e8858e03091a17c4703510b892a123c882c5f11c21433e142828f1ab1209e25981a900fe0184062869b0f421cb44138d4d12ea36226a6c4b30b26143c0d4807f22ce25d46aa809d19c525d615085ea904f12cc2c9850f00c215f41e984068afb17c4947409d82020c5c89b40238c9e008c04e8e2b0afa416c7068d4d104e0ea46f5910521fe05f487490cf1b6a00248858d790b8225d2882ce2b220a0a3424e807f00c2072487485c124e227421d4c82700fe06a41bf83a8904f03740729280875338ac146905b1c1a12740458061018a1a5c3d6868d075236d49688e21219612846f68ca28753416c7158e0d093a0a3403080c50d2e1eb434d87a10e5a1b3c413806d0d3a1e3c38d86990f5e1b743a082972496388493391c1041208340e1830d047a177c1d4526781160f3495348279c560a34706849d00c2193c6bc81c90b820814413840d061a0c5c287815b1a053536011809d1c5615f482d8e0d093a022c03f8d9313ce35e414885c124fa35346f581a924cd49f604e8d930afa038c95282951b69499e04589e71af2416c706926722a649c610c8db4a4cf022c14a928a8afb02742be80e31b6a03942fd8e20a47735e4715864f1c1a48162e08b3a8dbf0a54902457d804602747158e1709321b7c6f58d4d1b26172c2be9105a52a35e22bec023013a38ac6a68d9300fe05cc32790e91b6a08644e6866f0afa25da6a6c0610c9e02244f3829f0d4635e412783bb076e094414881c3039a0c341de8d4d042a07fc36587ad0dd60adc94f46df8046027471586df23c649246c946df80460274715849900fe06a40308293018a1a643d786dd1af21b7c6c985cb06fe072411e46df813a35e40118e2b093201fc0d480610526031436f8db504320a4c95546df81121a643d786710d2e1eb4346809d00fe01843278295240a092c1278ca304a2070c01d85e9a50e025c222817b82ee005a04ec02302f602742f486df220a037407292952475441604e802302f617a436f8719051a022c85e81ab00fe018406286970d361eb43d0868d0e821cb493880091b3a499c8ab8de5220a48ea6f6c2551bd949c601190bd00fe06ac04e817b0bd21b7c38c828d00c2031434d87a10e5a1a5c3d68741052e492c937905b205e455e045806122ad48ae0458061245549be8748de4a4c3031434b87ad0e821a6c3d0872d0116455e26084bd0ae6119420383cd08c11b7e0d5807f06fe1b7c14b92cb01161b7c06b8463006a0a5c14590bd00c203148ab869d0cba1e3c38d83a924bf0c34105c06d04151b7e36f80dd01ca49fc32e864f00ea25ea36fc28b0dbe4a74963522ba38210341e6857322ff497c2305157a17a0a2c03080c50d2e1eb434686511b724b3c045927f1c46441612a84a11bdb498494346dfa17a0184062869d0f1e1c6c0369271249642f403080c50d3a1e3c38d869b0f421cb434b87ad0e8201b482d8e0f1c461b7c9374d65807e01da2f4c09d02f6008c2f48ded1aca038c06e80e524760a649644d65804605ec04e85e91bda1c6404580d708c60f5c1e6827f20b642f40d5807f00c2031434b869b0f5a1e84341872d220a0a6496692b70b8235648978d651aba01041118076a20b008c38c806124ce48ac6b04ded8116035c23183cd08be119413f905b045242f40d5807f00c2193c1ca837f055237b406280dd01ca465493f865d167e17048bf4ded84fe06ac327869d0f1e1c6c6f6865d07522cfc95a897b03fa17ec6b84ded8d3a1e3c38d869b0f421cb485e80611af6383c8ab8579080d17a60bd8ded0bd2038c06e80e5247643a496445e9813a008c6f68719051a05ec82d808b217a06ac03f8061018a1a6c3d086cf0bd24b34968927d09424412968c651259f12dc2fe52cd8e32377c6b492c11b4917a601190bd00fe06ac04e8ded0e320a3403080c50d361e84367872d0d2e1eb43a0817b20b6492c96692cf0bd11a7e2e0869e8bd301fc0d5828d00c203142f4869ea59f416c36f902ea59b49f470345e98bd240ba34fd0e91ac117a634f876b0f220a342f4524b8116492a93ec28d00c2193c6b88de5039217041dd830d040940be8748dde9bdb008c0bd905b013a06ac03f864f06fe0a2c93e865d167e4a7481780e51bd940be32e8651253a17f485e8061018a) (ReplayFast.packedGroup 6 0x8c25987190956122c645817b190d44160bb802309661c64255848b1b1635b40bdc29102f5080e01d83d308d20264348868f0f421ebc3968743227d05de011817701b6038c06e80e5238e44141bf928d010a080c11d928f232a40a49485293862e172c55b5291872a15c431186170c9e38448ba92111ae20cfc18b85f3156e172c711423b894a12bc7034203804605dc06e80e5251a021407191c7220a0dfc06d8071080608ec2c7928f0406432c22f84790b4210fa947c06d052e036211dc023095608ea946d0291941080e2f990291c22388c2e58202a38f40a46d65105a052130e65086df1b1908ee0bb80e501ba038c01184a5229e38446d68ca10dbe49246c642038c9e48146b84177804608ec220905b095605dc10184c324fe38762498df9a4ce42ea261c08b004612ac23183d720b637c42c7859508be11946b48df90be6369493f82190082018403b86870f421d142614df9811612ac22f905b088242ec24984d31c0d080e0bb8023047612ac101849d091e387493386cb811612ac23183d7079a00cc014858f08be17cc269828b00fe01846b88dad1bf2072410c804100ee1a0c3d6866d0d96005c8648101061a055467d4e1da51e008a0bbc023047612ac2c785950b26143c045846307ae0f3422f846520b6080c14581a900fe018406286970d361eb43d0868d0e821cb495f8df1008205dc6b28e151b4a12ec8ca825501353856045846307ae00a422f8651052e492c94980d882ef08ec04580230956118c1eb905b0b1e117c23283cd0b26143c101828b00fe06a403080c50d2e1eb43a0869b0f421cb495f8df100821a643d786710d1a16540e4801702ee12ec8e3423b804608ec2458593220a387470191670a46385467b4e1d804608ec882848d0916164c2b8927f0a4640a490881651c3949fe8148e06a20b100c24a848f220a456211dc203004608ec93f92491c06459c2578cf70b26148c70ac1651c2949fe11d82030516008c4a185930a1e371c9338d6524fe0274701916719ed371e4a185931c1e371c29181651c5149fe01189430b1e16542c9850f04060a2c03f81a900c2031434c87af0dba1a5c3d6874106fe15c46b281c9047a112404e8dc7097e17c4908d17519f5371e70791671a0902760d4807f0139250e25784b31c1d08ee101828b00fe06a403080c50d361e8439686970f5a1d04011823b2492250c2c9858f0a1e165420383cf1bea13042168e109287080c145807f0352018406286990f5e1b7411d9249128601b42ee837f0046194406b84a5252208dc12885fd019a035c036807f03520184062869d0f1e1c6c92e4943847617742018203051601fc0d48061018a1a6c3d086cf06fe193c9248d6d128646140e489d1040a086410d839b1b52371c1e48b028477008c908823b1c32486625992668477080c145807f03520184062869b0f421cb434c87af0dba1ac40119247256e08ea908d21104060a2c03f81a900c2031434b87ad0dd649fc946521184060a2c03f81a900c2031434b87ad0e82008c95a82970476386425985f10b1e4864708423b80da080c145807f03520184062869b0f421cb434c87af0dba1ac434b87ad0e820dfc011864f248e484489f840708ca1124234850f24b620b411d859304a2033425980ad19494ad693f85f31c3149fe101828b00fe06a403080c50d361e8439686990f5e1b7435886970f5a1d041bf8023248e4844030913f080e1124287823d0b2607242598d7aa423018495a914f894a12cc711513f80c2101c90884ba840706a4011807f0c9e080c220808b20b612ac22f846308ca00d41eb914f2596279c94d824f049a0a54128927f217635a46d28df1092608640209195227e4b2293fc49d091e380493f92c50082473c04d52cb888219cc24790291b19453e25585930a1e022c23183d7079a00a401a905b072a0184327914f13ce4a6c1279233052a031434b869b0f5a1e84341872d258a4afc9658d68a57f0184203514f8956163c2ca808b08c60f3422f84650882018433992cf0e521cb43d687a10e821a6c25d80c51b1a09fc95f92028407008c8a78203092612648148e108407453c14981a9004601fc03080c50d2e1a6c3d687a10e821cb410191e31b164b346c49167095e338c2c9852302ca3642966d1e300c20f4c96692cf80c24ad2966c4a51b1a0f06203850f24321632101d14f052606a4011928102f6080c01181a900fe0f046b2cd6922ce12bc67085930a4605946ba43c181120a4c03080c50d2e1eb4375864f0782034c06b85932596459c29192cd04323594918d2310499359634d87a10d9e1a5c3d6868300c2070c0e681ff062e359466e52cd9b62059467352cb81121a6c3d086cf0d2e1eb4375829300c2193c6d28219259209441268031038607fc186831702aa33ca964c29305710f0604486510c9e092c1278251004e073413e83c1095e4a5a1e0c6970f5a1bac1498da504320f0415b420381120a4c03f81a900c2031434d87a10d9e1cb43278403259235b48c28da90432080410181c3002a0c3418b824f081e33dc0699258a59301fc03080c50d361e8439683d30bd2356495392b781ae4ad62c9850f080d4a9e04486970f5a1a0c030864f049e0734692803f043e01da2f4c3d301120184062869b0f421cb432785c1246e103c287859301ae12941278dad0386))) (q (ReplayFast.packedGroup 6 0x33746b48d6d1af60f4c714913e99bb01fc0d48061018a1a643d787350dba1ac434b87ad0d0612cc25784ab01aa008c6eb8e0319ba15f42284dd780fe06a403080c50d361e8439686990f5e1ac4011864f1bae0dfc0c38b2901f6004c08085c1080e4a8c6824dd780fe06a403080c50d361e84396920b250217045739153246e08546a04405804601fc03084051be2375c6f58ddf0356416c6f085f324661c6406286990f5e1cd48d0921a9be3124424683e69baf37c420280230c9e17cc91992d500de375c6bc8d7b0cba2cbc439837f1aaa0a5494e4dd780fe06a403080c520b61a643d787350d621a5c3d686830352008c03f80610c9e489495f837f165e06140c38193000601dc10d8dd7249e4b226ebd17f1bad4afe82d806f0d3a1e3c3b386990f5e1cd40d4802300fe482c95f865d0b06165c96886731b22114420c84671b0d489634c87af0d621a5c3d686830352008c03f8061000e004c03b81870306086c10a837f032648948bfc0f522fd4b563278e0d1c1e1974597887106fe3624968c29525a14b4e03080c50d2e1eb43418077000a2742968c64f0112092c8b7c2cb01b137c6202802300fe018406880d7091637c46f58ddf0356416c2588de124661c6406286970d321eb43d7868d0e6a486c00392d122de3612968c64f0dbe092c64a825108d2026a90dd24f08a2361423486df1929468682d8de107a2106c6ed4df189161014011807f00c206a46f89233018a1a743c787671a7a468490d52c98cba385a95fce171b26114436f84691945380634c87af0dba1ac40d4807f2176482c9238e00a43706a42458d79256e35ea8d0d05b0d3a1e3c3b386990f5e1cd40d4848b00464684700921b256f1974948c59b0b05486e0d4848b01ae0344011807f2435380634c87af0e6a1ac40d4848b019a0344011807f2176482c228837f08ca119c23481851c0232940c980590155486e9458e17249e364a8e0c65d0b0d468634c87af0d621a5c3d6868303520334011807f00c2001c0098077030e060c10d821506fe064c912917f879206ea69ec0230c9e38346b48e0f0cba2cbc1bf8d8915ce34f410a89b29be306a424580d701a201fc32784ad0962380c6b4828f018a1a5c34c87ad0f5e1a3435886dd0e6a33742288007248e362436f824b1936094404d4cdd851e0334068807f08ca119c2348df119361b7c02c8d89243602b22bec1a900fe0184003924700ee362410a8ae71a791016011807f00c2123c2be85f3246610146f58d610e3206ac2e080c5181a1a5c34d87ad0f421d0439684c10aee19ba202c57d0be648cc247802300fe05cc03081a9018a1a6434d869d0f5e1e843c786b10e5a1d9c337850f01ea10140458463005200cc06c829502ae1c22202c69b0f421cb434c87af0e6a100c247802300fe10148e08cdd230a17042288e29a49e11a46aa86df190d33762478023080a1a643d7873500fe38ac70c851108a238a423384311c0110161e984051c2e386434fc65d181919be2018407081a0f341e99105230a38622bec48f004601fc030857d1bd635840d585f30e3248cc2e080c5181a1a5c34d87ad0f421d0439684c10aee10322bec48f080612dc03f8061035217cc91984b5018a1a5c3d687410afa143c33780d501a2055c0bd80330b2a45fa337c07f03520184062869d0f1e1d9c34c87af0d62035c068802302e6193c384928525162b9c127851b19ba070c94f8ce08afb1a6c3d0872d0d321ebc35886970f5a1d040d480cd01a2123c011807f00c2101c1e6801308c2060c2328193097616540de417b819a0354311861702b646840e0417780c21a6434d87af0f421ac439684070352008c03f801307a6061c1bf857c8047008c0bb817b01c6039494690e9238d05ee0bd866f25924a4415185eb001119be95f869f004615c495b9291259240a403f8d711b5a381c908821920b6069c70884990cde2d8c6c652b782f605dc95b8718a59f17c438c52c9a1d24a4295fc4b70ca24afc94890e90bf94afe0bd92b7a5224ad615385eaa5231a7c011817b0b2605dc937cddf22ce148c67781651bd11a7e34f8023224249bc0bd8177004617ac153928da0523792937c69f004605ec2c785950b26143c0bb92d123a7123c03085eb054e0f0420383cd07a644146f0469f804605dc34f917696230cc41dd469f8d3e05ec70a8177162201840bd80230b26143c2c78595091e2a1a34fc17700461a7c8bbd02924dd40be24e84030b26143c030902f079a0f4c8829185081944160458462a1bf437c06c502f893a4b3a34fc1770be61c6434f806102f6008c2c9850f0b1e16540bb85f30e3212741e0840c950f0f4c20383c1950e1ca20bdc0230ca2129425985fd02ee008c257902f004612cc25286510bfa05dc01184a524de008c25984a50ca217f40bb802309562c441e08177004612cc38c817b0c9e172c8bb8b428783008c255817707822c468748de08783122c03f8177004612cc38c817b051a01840be80c50d361e8439686970f5a1d041e983c082f7008c25984a50ca217f40bb817b23c6474a0bdc177004612cc38c84ab094a035c068817b220a2c44946817721d23252588c651011a11a42428b10a20b193c6c58de104960b241db4b118c9e2c3e5888b150bbe2c3a0bdc1770046122c03f817d02f24414101817b251b1b7c8e9417b82ee) (q (ReplayFast.packedGroup 6 0x8ec2f5920b1b8e454c907520b9bca1c6407c924b241603628a9c64f22a5483e6ca8d851b1a197407c887301b108ee11d844b226a383c90791a1240d483e6f284a31bbd4686327837f0cba2cba707c44b1c46128c70751359b1a128c6c4444b894e12c47034203a1d205d4202829723c6008c03f8061040617cc93180c50d321ebc39a91a1226a101414b8175040617cc03680230c9e112c8a9c37f165e209432e80d901f2388a101c175080a478c03f8061040645fc93180c522a637942528deaa2a71a643d7873502ea45fc20291e3004601fc8a983a9094a12ac8a78e011c2145fe25984a71c41080e0ba8405052e478c011807f00c2080c93180c50d321ebc39a917f234336146f28719249638046f0517f8046193c2be844b82ea10148f1922e8407193c2538de50afa36320bac405052e01b4011807f0c9e112c8bf81a9034e43a407a8cdd19de03642c98535010a022c4128ddf192a37840ba8202a2ff43a42258405052e01b401191a122fe499c6e387191bd6377c82d92a5241719bc6f04dc7852e478c03680230c9e481c2c98dc71c2a482c1bf8b2b104a172c9528e02a417362429a852324e1481e3278e0d1b2638ac82d837f2452385a8bfc4052342478c01185f322fe361438c8ddf20b649e28d0c44b080a478c011807f00c246842f99263018a1a643d78735226a361438c8e011c2a378289ac69b0f421cb434c87af0e6a1ac420291e3004601fc03083a90b26143c70a8407226a004c93a43a9804601fc7158d930752380470b51a18896101414b91e300da008c03f80610be6498c06286990f5e1cd48bf8d850e3238046f0808b249945fe2258405052e478c036802302e6193c07a80d9104a21cc32e8cac889743a42254dc5896233cc0b18dc49c030f4c9274dbd880e004c1e9815119ed2c9e3278b2f164e15dc58f444b889636f40d48cdd095e377a6dec44b080a478c2f980231b7a36146ef871920b612bc93d4dbd880a478c2f9926300fe0184062869d0f1e1d9c22580230c9e380495b89111acb0dfc5958b2f0bbe2ca2488cd93095e3622225c5f3080a478c011807f0c9e112c0d481a719ba361438c8cef095637842e58b2b02ea080c4888c950346359466281691b79112e20291e30be6498c011807f00c2031422586990f5e1cd48bf8deb0e3212ac6f083d3243545fe20291e30be6498c03f8061018a1a743c7871b0d321ebc36e86b10896033414b806d0046454c1bf8187002208dc128925ca2a7478c6c984ab226b1a6c3d0872d0d2e1eb43a091e3259a362a225c5f3080a0a5c036802300fe018406286970d361eb43d086830e5a112c38c91351aca36f410481cb1a6a00fc1108076a26b15c420186170c42150c677851b17b610342ef8bde889701fc25b84030ae212d40668405052e01b489a837f089544d625b8405052e4af26b2c29700da0ca41064d3d9bbe36242be8e0c99bb06a40d58dea96c3008c327817706fe15dc5974405a1d21012570d13501891b1e14490c88cdf02249118866880b101433785fb1bc919be20280230c46185c33786c70be62d8493f905b22ce0cfc9358dc723520c5c57285e315c12d86245858f080612748ac8e2310cb022c267845e8d8f122c2f990bd1c56127424c924325a919be0d4840500fe018436388650be648cc062869b0f421cb4337902f1aca1b1c2028865035201fc03085f32466031434d87a10e5a19bc81785930a1e15c404e9029242119be2c9850f00c219bc6e348658046193c06880d7094a12ac8a7823b1ae238442e08c09165230342e5839925022d84164824a8d8f1014011864f0d8e17cc4328d791ae235ec32e80f9165e21c443980d906fe483a432c1a900fe018420286c70be648cc06280230c9e2194201905b19ba34f41bf8b2b240e2cba69ec06f1a7a38846c9914781f238a269ec06f0046197443980f501b20a549174cdd835201fc03080c50d321ebc39a86dd0d62008c3278e23241642ec07c837f0392491c2288825030a08dc2328095032609440578ca490cb008c32792d519ba17044328b29181a0dfc32e92d11b251b1e0d48405004601fc030864f01a2035c2f99233018a1a5c3d6868d0d8e451c69e84a31c4235c4711865d165e0dfc6c684c315ce093c125803b1a8a007c01881c304a208540f4809705da04840c9813b199d451e0d4807f00c2031434e878f0ece008c8a38d791ae235ec6bad1c10a2210dc6ba5147835201fc03080c50d361e8436780d701a2008c32791530b822ca4606837f073a19746c991470409454e0d4807f00c2031466ec0230c9e38ac905857d86fe196c597440599ba15f46b0840522a6164c2c785f30a1e165493783c11bad454e011807f095e12cc2558ddf0e3237842e083d3246e486c395913f8f5e1cd22bec57d19bb123c249848d0be642ea2bec1a9080a008c03f806119ba164c28785f32466031434c869b0f5e1e8435886dd0e6a1cb46eb857d1b8e3594037905b22ce0274939928101ea38a6044829501b115f62c9850f0be601fc0d48061018a1a6c3d0872d1bae1a643d787350dba1ac434b87ad0e821a0c2c785951ad2383c25d84650afa380c64dc08b08bd15f6011807f0afa11a49278c9b0dbe36226ebc0610cdd33760d48405004601fc03084af096612ac91980c50d2e1a6434d87ad0f5e1e843a087350e5a) (ReplayFast.packedGroup 6 0x40c2f8840500e6008c3278d71046a3792081c5f1080a01cc3278d711b1a379414780890542093c12581a903860944081440580e605d40118dad08ae1014461c687001235646dc86510c9e17046048b29135a085446182290b9608cc6d48a31219609e2461cd7f053e276222bc07302ea36b422b86878842369222bc1751b3a06a403f8061080a36e414980c50d361e84396807300461a1c8f184571afd1a1e6dc8dad04061294817440582ea01cc2f88dac80e705d401186230c2e193c039848b091e124c2468df12176387495a88c3080a416c8b38de11ada1a1c41344058926123c24690bb1be2008c3278d691bbe380c10c929b080a4b2a343c33f19ee170e1bf8317156508d610c840480e712dc0ba865100e617f2082c223043244bc6ae400380fe018406286990f5e1cd435880230072001c0018005007611440c18103194a11940c982510161040e03f8061018a1a6c3d086cf0046086486281ff061a47a2039c0730c9e040c15383bb020a499c19283311b8904160ba8105256a193c15383bb061a01fc03084b3096235a47068219050606ac5b180c5237e3622082cda509624ad2081c0730046193c08191e324ce12cc2588d3c820701cc3438b11020606a40d38cdd1bbe4444677410380e61a1c588802300fe01840818ddf1ac2416c4ba8219050637846c280c50d321ebc2f586b10e6a033c065918104a209541298c951a6a015c05680a908ca064c22a82330309040e03986870bba008c03f80610c9e0a1406286990f5e1ac411a837f16562cbc0c3810502062ca42d7863b0b862d8690f877e846b01cc3438285046a2c46011807f00c2193c06880d7096612c466e8d691bbe0a3c10c80c50d2e1a6c3d687a10dd61b3c8c082bd04a247a4125830d21923622343c5dd02ea008c03f80610c9e36746d281a920b612c44ba8da924ce35fc8f290cf16562cbc06285cd16521a6431d87af0b861ac43bf81870f620414081921c80e712dc0ba865100e617f2101cd9d1ab236e46da81778cba1704606407382ee4ad40bb926700e606a466e85930b1e143c2ca91d280e705dc0ba807f00c2080c90480c50d2e1a6434d87ad0f5e1e8434186b10e5a1b3c22b807306fe358410c90c900ee0c3400385eb080e034c287814f02b633ba039c02300fe01843278187000601dc0398b2c88af01fc03081752412031434d87a10e5a1a643d786b10452008c32791e51046061c07d80130202101c9518ce6840705d41018457219e0a0c6b04457840605dc11ac97500fe0184062869b0f421b3c34c87af0d621a5c3d686eb0d06008c6aa8d85043201dc0018005030e07fc1cb82bc840705d46ce8d7f2536209c6e38db482ef12dc0ba86510bfa080c06b864f096605dc66e8b1121fd05de25684b30406478c06b840302ea008c03086170c9e18840bb83b707760ef418683250662150c343845705021ab45ed8235163d115e0ba807f00c2031434d87a10e5a1a9c6de86ad08ae374c0b18d0288af115c92b46ad9b6a146c67346878806364c6c58ce307a6324c28d86ad0e66101a0bbc4ad0966080c06680d701aa03440ba802300fe01840bb9209018a1a5c34c87ad0f5e1d04358925b098212f423286871c2e37ac234837f194606140c980aa8d0f165c5b08de91bc2119c2188dda82ef12b4259820323c605d4011807f00c236146c98d7f1b160a141e980c50d3205dc3d785110e6a364422884670862361a101c4b702ea19442fe80d702ea018432784b3040603040d58cdd1af236d41db83bb04320ef418682bf2442364a15fc0d701a2193c127824b0386094488142038966035c0ba807f00c2193c10183bb061a0afc6bc8db504320a0c06291bf1bf10afe0ba82bf04521a1c8d982891ab11a1e15f80d70c9e080c1dd830d076e0ef4256817500fe0184062869b0f421cb4367868708ae37fc6b6445780fe0184062869b0f421cb434c87af0e6a1a5c3d6874100460f4c22b84070a1e449411984c10b2a2c9a343c0d70c9e0eec18680d100c235646d4912307a6086c2038d990a3646ac67342bf8c9e035c10183b7077a12b4068817500fe01846e0824f049600c40e682511bf238541418d25007e087c03b86870f421bbc15f4e1581ae03540ba80611ab236a44ec83d3007e085403b86830f5a1ca4203850f0a36055c6734df981ae034432783b7077a3704125825100c2031434d87a10d9e449406b864f07760c340688d5913b208548914dc180c235fc6aa828304323702101c4b301ae03440ba802300fe193c1018d791b6a37ac10c928b1b2610161bf89708407035c068817500fe018432784050406093c0e68dc71ac2367469a8283043200fc9444dc782ea01fc03090cf018a1a5c3d688678e82166c2604405895a0334068817500fe018490480c50d2e1eb43a084c1097a2d842328d611bc2367423484670432460464a91611bb5080e066817500fe01846bf8d851aaa0a1410c80c50d2e1eb434186eb00ee0ae401d803d04a2322c85f8cb882eb008c202806d23c60a5c0ba848b040637e493485eb1c2a1c6424c8dc701f2036443985e310cd385685e80230c9e481c1bf927f104a4a926fcc20309160a5c20184951b8e492c2fa91589b8f385470842038916123c249848d1bf105d60ba8203035243a48bb8cdc840743a41018175080a0a5c8f1806d0046))))) (q (q (q (ReplayFast.packedGroup 6 0x345c6c4912d0321040e001818d0892008a039c1ad0362340c3e58d1e8047020c03092b28027018404190f7246d000e011800301b6038c072801300e64ae46d6808511860a9c25390dd21bd01ce874801382ea008c00180e301ba0394039810300264a3464a87191bd6432c93c42039ac21c646ef85c11811004e3278023002605d6011800301c603740728073020605d495c91c71afe02144f382030d0d05d6011800301c6037407280730bf6040e3278dad1bca388c6b284c280e701cc25385f50006038c327802301ca040c0098d9c825743ec39540738006039406e80e30046193c6d68de50986004e1bf897100ea000e0118175000604ac00980bd001210148d4821906f9004e2f8817500e6000c09580130916030c011807f0c9e36b49338d71043228cc4b88233135d004e2ee83950916040c96780128257000c011864f0752112c85e841708ae0dfc5958b2f0bc604aa22bc003089642f403991d90e3237ac82d849d24fd112e2f8844a88ab09544f8444b8752000c24580730046188c30b864f1bca499c1bf8d710896381c82d8e11092e48448ba8317067e2aca225c0030916499c0398495093638443658e2087cf47a457f43a980060ea485e84170256127424c902907cd105e00190bd00e6388c710849d093249fc82d8e10880b443c6dc43a9800604146c283a90ce6110424b88271b250ea624d910b2596364a082c48b12e9040e6d68d7f054243c2001c175004610140018103017a0024082837d936626bc2ef89ac857f018410c82be8027363414f80128207000c20280730c9e0a9c1dd810305020df42f8830d00fe35c4198926719f6112c8bf8101034e49021bec40502060a04001823b8c9e08d615383bb061a0edc1de818580c24aea081c003054e101403985f10027193c1dd830d076e0ef40308d8d0112279c351824f1ae209440e182190506440a001c40500e605d4011807f00c208d400191e32472031434c87af0d621b7439a810306fa0ea40c28de50e32377c82d8de10cde172c92784550026005423281830472064c1288255192a03bc0574185847648e411a807f0c9e0dfc5958825030e0614963801101fe04040c9823704a20954129919508ae49cc8d085cb240e459c70143a986fa040c039823500fe018420281750006478c91c80c50d321ebc39a86970f5a1a3401183a91bca1c647008de10116432c2508ded19290ea61be810300e608d403f8061080a05d400191e32472031434d87a10e5a1a643d787350dba1ac4011864f06fe2cac5978825030e0614009801101fe064c11b825104aa094c963841708ae46842ef83a9081e1726287859288af335c6528d5100b628c220bc64f00460dfc4128b2f00fe033425284a10752494432e80a919ae016c6a8437d80e608d403f8061080a05d400191e32472031434b87ad0dd6363420b837d0842362220bcd852472360c1df822305790df61be800323c601cc6c68d850206365411a807f00c210140ba9239018a1a743c787670d321ebc39a86b100da008c0b9841720521c241d492592381105e8f1807f061a0ca49418ce30b26040493e437d8006478c0398d8d1b0a040c6ca823500fe018420281752472031434e878f0ece1c6c34c87af0e6a1ac434b87ad0dd607ec01181730c9e129425087090752362c0a391c10cba146428b8b2f1822160c1be85c90c161e5c33587b1057a0e9c3818223063d040e039823500fe018420281750006478c91c80c50d321ebc36e86b1054a040c20b92a91bc9105e039802300fe193c1bf8825030e061400880ff032608dc128825504a617c46678ca11a8a499c02d80cd0151040e15291e325523632001c073046a1014011807f00c2040c91980c50d2e1a6434d87ad0f5e1e8437586b10dba1cd436784570006208c6f28ddf0e32416c6f0924f07a2105c6ed4823804601cc114823b246608d403f864f06fe2cac0c38011046e09548ca8823162346b46bd482380e608d403f802306fe061c07d864f10462cbc0308219219245141868bdb02aa49da001c45700e608d403f8061020648cc06286970f5a1a0c20280031bca377c6b08219082e4b0c6ed400388ae01cc0018d69084235c2001c45700e608d403f8061020648cc06286970f5a1bac2028175004608649638b2901122c4400189b317b7193c2ef8b2b07320af2001c405043201fc03080c50d2e1eb434190bb000601da594c457020601cc0ba8023055236543398d89047611040379281240e1974439908a9623022406286970f5a1bac3278ae113a20c340e191e9049a094415b445780e608d403f8061020648cc062869b0f421b3c34c87af0dba1ac434b87ad0d0610140ba92c708ae2c441bf8d610e3208642e09144962305d4011807f0c9e2cac5978825030e0614594801101fe064c2ef823719ae4b14128825500ba3294518c0ef0151115e081923300e608d4202807f00c2193c22b8d611b0a1c6410c80890b8227444ecc1c3049a09448c04457804605d40398103258e08d403f80612466031434e878f0ece1a6c3d0872d080a115c6bd8d5513b240bc6ba8d7893b3035c9534457804601cc081823500fe018491980c50d361e8436786970f5a1bac202864f0432115c0449181057a09448f4824d061a070c0ff44578806193c6ca91c30b822ca41ce8c0c846b06a49468cdc8207) (q (ReplayFast.packedGroup 6 0x188403987358b261cd42c74797a2124ae222bc3d3092a020c867864f010e064408487cb00c2031434c869b0f5e1e8433886cf082e115c261cce102ba32d222bc64f010e064408480fb0f9601840e48017007a32f46548219062e43221e0c0230006346493383d3092a004c0018d0d01c6115c2c785950b26143c0018061080e0f048148d1a88af000c68482190bd60a8468581c9092a020c14280e3031a01843278073018a1a5c34d87ad0f421bac3a086cf0be20ae415e81ff1a3608cc1cd84bd08922cba011c0130c9e034425884c30f9606440848aff0026193c06b80d10986064401880d50412008a225d209247235fa011c64f01a2004c261819102121f2c25381030046208a081c44b19f5008e1e9848b0026433c00184b300e6129c22b80610c9e035c06884c3032200c412787cb0212279c04080c50d361e8439686230c2e0cfc31084b10a86438c0c681030046101c8f483e708d21ab48928233221206dc5938ca28987000c2598073094e115c24580cd01ae03440308d0d1a32346c142808300460314232846708d21a5c68a8c810f5a0164056874104a213048928595062b0ef40e040138006193c0098d1323ee05d604381910212057466240138be619440ba801323c60a5c26187c7040e12dc045845f08c64abc947401382ea000c3278013062a022c82d84631a2e00cc0c84315802617cc0ba8003031a193c18a80870f9606442618109052a25c45188d8b0d3f193c043819102121f2c001818d0b96279a18cc64f010e064408487cb12e10c560018d17040e01bc96840138be648cc0ba800300c2193c00985930a1e1a7c220808b08be118c232803500660f341eb90a71a2a3484684917b0082127420787290e561cc43d687af0ed61c8c33886d307e60fc45768003031a16b403090491a1607248a291c5002e085418c831509ca45c234fc1750026164c287858f080617cc91986170c421a7c3e587358b4214fa34fc40322b2000c0308d211a12346410385c107a62b9c2078d070e62071410a876b0da60802009c5f3246605d4001806100e6004c220808b08c600cc1e690a71a42347c8bd849d0cba1024449872d0f421a6c06280dd08ae432c64040138c2e17cc201923302ea000c0c686230c424564009869f0f96130c19f8543052a1b2c04087350b96461470b8cf70cba2c4239ac64f010e064407d87cb000601cc68292851af60c5c89b80dd0f2d1a7e0018d1b1a42342468f820701f219742e08089052a224406c40138be6100c8ac800300e648cc0ba818d00c2188c30b864f01ca004c04387cb0322130c19f8109052a1b2c39a8081018a1a6c3d0872d1bae25c428d90b8802703942019159000634846848d190b82004a261c64f0985081e001925482eb17cc001818d01ae05d45ed80730d3e478c90182071c1e44d42e58cc91c06128c708420781ae03542f991e30f8e1f2c32780d1032200c407d8bdb0916100c103830d1926492c22b8e2119f6363428d8ccf810244da649c5fb09691f1e001818d1a36348492587c68d3f000c0ba8bdb01ae03442f9864f0d3e324c3e58191006204241278a331993416c9258e069927346c2518d1697b7035c0688003031a193c252914f0956346c70881910b9600c41278d8c8d3f185c2f9840302ea035c00186210d3e492c7118d1b1ae238842e087cb0cba33ec2a18b118a362fd234fc00300e617cc91980d701a2193c34f87cb032200c40848827849e28ca365cd930e121b2a34fc48b01ae0344001818d0c9e34846848d190f8e020c57386df049e341c64081c301ba4a7a0bac0d701aa03442f980030c9e1a7c0ba80731622478c90188271653064401882089623000c34f817500e617cc9198b1082eb035c06a80d1000606344a192a5095605d42e58e029623035c068864f104e1f2c0c880310212093c519905b15ff33cc0ae8cc89467000c0c689e712e228c62e5882293cf01c48de482781ca122c06b80d100060634030864f1a2e348482d87c71a322b9c36f824b0106341c6408251018a00fc234916301351a7e06b80d501a217cc327869f032200c410486878c9e035c06881910062093c08487cb0006063434384ab104e06b46828cf7135b172c6714827a406000c0c688270e122c442e089719a0a230e0ae8cd6904f03942458013104733dc0ae8cca8d0f1f2c3118617067e100c32780d701a20644018824f2406042401980e5096e122c001806100e612d423084650e6a1a1c941808125651e5e8848ca48e6b340c0ae8cd48d0f480c07280610d0e1c2404092608e1336542e08d548d0f480c07280610d96020434346cb9b2a3554671865d062e2bd234fc0e50916000c0c680611a420a4c34f91e320921f1c25580731a3e031432e86970d361a743d687a10f1e1d04396876722ae4a4234fc0031a420a4c072848b031a34242e087090f8e12ac68f86cb0d3d1c26001806115ce1b7c6838c81042a456a365c0031a4234242e084030526039425b848b00c201cc25a8d1f0cba224c343c0c50d2e1a6c3d687a10e821cb4915466f851e3552261c0870322009494e4457800603740728ca12212346a225c15d199d040e00184b300e612b424580d10c9e040c68c8e171ada1f2c0c88cf701f60c5c92044178f96338c327808703220424202c15d19710ea6203837da1e61a0a0bac0030c9e) (ReplayFast.packedGroup 6 0x35b42b38d788007004c8748009000607bc00940098026000c32782a307760c948f180bd0046442487c8009016e485481a40098006004c0118009017a021c151806d21c6193c1db83bb03660364259833101fa339c0d78db4817b004c001864f05460eec19891e301fa447490c82068007004c32781030116000c3e581910066118c06b91868007040c045802301fa02cc06080130006193c6848d0d017a342c14f83b70776093c1de830d006a0afc23140bd8046000c6868d090432040c82d8d17088203f406180b30182004c0308175017a45ec33d914482eb03f405980c10476004a081c0130c9e040c04381910062446c08180230026000c0c68175017a0f0488490f9016e105c2e58255193d05d600987cb054e461a081c02301fa02cc0608013000601843278d091a1a086408180890d460a7c1278251076e0eec0e1910c8207000c07e80b30182004c3278207046a342a07ec01301fa05d4081802303df0c640044175802607e48748796820703f4045864f02060644019846301ae05d2081c0fd0046416c009800300c2342468b8d0d04320a0c0f780bd093a170491a87d916c503f607e8103231a004c32782a307760c941d4816323a10ea6009864f05460eec1988325000647cc0b491f08207004c07e864f05460eec1988325000634440b18cd881fb004c3118617020607e43e5879714c203f41e1833a83f3038c00980031135040e009810304fe07e43e5918683f3004c0018d090506226a081c0130c9e040c04381910062446c0fc80230026000c0c6806100e2193c1d480bd0782127424c91a90bc2178c339821912f608cc82a43a983f2122c95a801283f3040c0098175053e07e404080831b1507e6001818d0046004c0818175053e0a9c1e080bd082e172c9608d6c82eb1f2c8c380128207008c00983950006343468c8d090206126424692cf1a35040e10c80031a32020c00980610c9e03145b1869b040e342c3d082a70d9e45f41dd4023a1d2004e001801323ee344c32781748027004c00180610046022c82d81f900da478c2258319020602cc06180730956164c2c7910508be1f1c28783cd08ca1f2c68b85a3080e346c87a87288207416c04580030ca2193c0818d17032200cc1d484628207022c030864f098610140c88797006604242318461091612842328103018a020403e91091915040e34b87ad0e8212f40814405800601846868cd920923484071849d018a1a6c3d0872d080a44141e684070a1e146c2c98d1e8987000c03087cb1a1a412469080e3093a031434d87a10e5a10148828033079a4ab2202c651075312842fe4319895a499a0fcc02320b6004c001806103f202cc06180730956164c88287c70a1e0f341eb87cb1a2a343468b8d09008208641d4807683f3008c82d808b0006193c0fc8d170f9606440848afe83f3004c01190cf03de416c04586230c2e193c31081f90f96064419f803308c61a1c25084ab19f635c47118e210a860c5c32e851b15bd07e686781ef0882000c0308d211a1a34248bd849d01c60864969867b001a08020f7d05b00060184256929b220a00cc1eb90a71a2a343468b8d0920920104071821900ee1a0c3d68697018a123c2f88d1a8047008c0f791e3040e193c043819102121f2c411802303de478c103864f010e064408487cb000606348f1840483df008c00980030ca217a4009802303de48cc365864f010e064408487cb1046008c919801303de1b2c18c84c3092e126424681f8898747543278087032204243cb87cb0d3e130c04186ac8d3f459467343198d3e0c62365c0031a42081c6868d191a2e342404184990d9606b4039916719b11b2e10c80e30112000c030864f018a1a5c34d87ad0f421a0c37586cf0d96336418b89d903fd1b2e10c80e30112193c365803124611b2e037806102aa0c340ff800500ed07be01181ef23c6081c3278087032204243e58a32880b115c20285cb1185115e4d68d04878336a46bf85cb1b7107be20180230026000c91983c10f9607bc03987c70d0e2f6a0f7c013004648cc1e0864f010e064408480310c2e1f2c20186210db21cd4011923300260f0404387cb0c9e064408484c30046004c91983c10f961b2c3278087032203ec3118617067e1e5c201915908ae07bc8ea86ad84a21ab2365c6210c2e100c2a180831c3233dc70b91850a36216a356c21900c246020f7cda903de339c3568083226d115e1e087cb0f2e100c8ac806108ae1b2c18c8da9010207248c292b08db3193c06b88268783100c8ac80030ca234841038d191a120f042f4d11f00e50f062e080830006343410c80e30bd2347c32e89c88047008c93383c10046004c001864f1126021c3e58191021225c40d680730f8e164c29186d919fd25c600980230782224c04387cb0c9e064408484c3004625c42c9850f0b1e004c1e08893010e1f2c87187970c9e06442f582a101f6007401890cf0ca2279c10c9109036e09e40f99035146324dc49a83991291279e6d481ef19ce020c89b84d7091a36b24b8c01300460f0444980870f96193c0c88025021200cc57f86170c42489a449d0cf0006346468b8d091126164c29a85232155224e00180831a1a0864071806100e6347c35292aa8783008c933802308060f043e587c700261e5c3278087032204242f582a108ae208a3e3c0030c2e))) (q (ReplayFast.packedGroup 6 0xdfc20b8d8b1b52000c63486510c9e09e464f825501be27c411b89f90dba1ebc34c80c50af6385c8148e11090a123c4f68e0308da10746fa409d8026027481484c3085e109c20b80fc801310bc1bf80f72052433c0d4807f0ca2193c2b38d7900ca00243d786990d9a1c5c22680c5057e10e415982b521922b441cd827713f110e61bf80f70c9e2c14224918b15f90afe21c80692052433c0d486170c420ef490b830d21a20afa226d029092a108c706400980fe1ac436e844f001103f6814800301fa31d2213c37f0026433c0d4807f0ca2193c13c8455084e095406f89f10fd627d42b3844d1af203140e491e688ab000c327902d08aa30ea217c37f01ee40a400186510c9e188462b8db50ace209456882771a5a27c412b8c8f009a02b4883842f08721c1c65e8da11b6213e458b44c3a052433c0d4800318a635fc6aa8d9300ca125c2b384170006314c8148d9301ee01fc64580df018a1a743c78767098606f42ca85a50b02364428884231b11130e8ae903886331a74062409d80260c6404e8d5506fe105c6ac8d551ae219443278279090a321c234825513d90276009831908ae105c04e4463891a468a04ec4b30b26143c2c785950ae2019486786510c9e09e4242846306fe02746d68ca104aa27d44f8845f889227b204ec065035201fc24684c3191e039c062809d0d3631fc3d0845f22e5130e2468065035201fc07084690a81118e25985930a1e433c0d4807f1afe322c6c680df091a03146a6869b1b121e8422fc3d30cf9115e20b8404889f09448af91070326335407f8180882f0134034909e880b19443278279090a10141bf8427082e36b471082550ace27c2213c65104f2193c6478ca30ace0ea44f844178c9e11a44f68b0d04aa159c6da44058ca209e46bf8c8b1b2636342b38469141a0ea656890348633433c0d4807f0006313c6368c5318ae0194073848d06fe072406286990f5e1ac436e823704a209541298c3b1896021402b910701d630fc05480ff03260602187c05120b9081e0018c4f188631e48168c75062e0ea2081c64f156e2acc2248ab0817b040c6c940138026000c1038c468027004c001820718bd004e03f85f30c9e004c0448295049e009c12582510dbe2b9c0d4830f0632081c00180bd18d10c6607c84a301b1081e00980890c9e0a54103824e817b000c63c8499189e019405e430f80fe06a42f991592296193c0098089052a093c013824b04a21b7c57383190782081c18743c181f2129406c43198be6193c0098089052a093c0bb820781e6081a0bbc003189e31e4632902d02ee31d2187c003017a31a2103c0270407007c03c40bd8006313c6368c4b18760a3c022846901c2023e8fa809a8027193c00985f3046a06a40d38cdd1bc235846c2871919de459c2e58ddf040617040be8b3a8027412405e85f3046a0c641038013000610a462f40138c46185c19f80130c9e0dfc0478d6d19ee386403281c902020c5c55d8ab70cba177c70b8205095e164c369850f0ed61aac0a8408f8c46185c19f801308060dfc18780f3011e101418b92491a090afe2b3926d062e35e2047c37f0c9e202c4068ab3156e11342b384570b96113c0808d7b1c56250c0e485930a1e02740a886a90d4e1e3c3d086790dc21acc00b8237030200e40478251032602a46524207863217cc11a80030c9e081c62f8de11ac2377c38c806901e617042e582bf0405081e30b85f3063208d431180bd067e193c1bf82071ada33dc70c9185062e2ad2103c3190be608d43118617017a0cfc1038417094a0f0220bc6170c421cd2209c55f0a7d0f061bf830f0c9e104c1e08ab28827193c2098d7b19c2172c18891e11aba0f2458244138c9e0c5c6798d0508ae4812202d2491af50f06328864f156e1124558843509010c3e001864f189e310c9498c78840f0dfc3118617067e18842a1830f0ace081c71543198be608d43118617017a0cfc0098d851b1635546718d95062e126418c8403078212bc2c9850f013a40a40018c530ca236340708c8b080a10742404405809a021407980ab034629621e0cd9324ca0ea632e8ae4863336546c487090cb22bd2187c64f07ce2acc58f83c9029e33841878cea83df188c30b833f0006193c6278c4318be40b42e140bd817a17cc11a81f900d607bc0bdc17b208107be03586230c2e07ba15fcb3b02f2249411dd15d00f108d69298812840f172c91d41f98006193c6278c5f18d231e41bf85cb165640b48b3920518c907be1e48337031b1bb40aa417ba2ba42a20bac06b0dda055a07ec5670006193c2be8c5e817b01ac00990490006314c6c58d0b1aaa01942f98d95093203f406180c5017a000c6298d0b00d6364c08190a922ba108c21385a72075030e6c58d9509323554032869b0d3a1e843c7872d0ece05d40618d9282eb000c6298d8b1b2a12646858d850cba159c08185830b0e153c2138d9081fb000c6298d8b1b2a12646aa806500d6004c07e80c502ea02f681480bd1b1905d60018c531b26040c25184270826169c0bd41039b2a3624384922c81fb365424c8d5500ca361434d869d0f421e3c396876701fa24441e98709081103f624c865d0ace160c2c385950a1e05ea061d1670b26362428783d30e12103a05ec0e11916008e026909e8027004c14582891ac1004e3378d84801308dc00881c9030e) (q (ReplayFast.packedGroup 6 0x2f404b868f0f5e1a6423180c518da125c8148c74817b000c128825523aa314a03cc079052e01b400480870c9e2ca204ec033080101e600480870c9e06440188079011f193c57640798c9e00240438191003a009407a87cb0c46185c19f8003011e01e462f408f8c9e021c0c8801d004a438c0ce80f5221205cc1d087cb011e01e40018c43187e057c62d408f81ea0f2403c83e7000619446278c691886314c18b84490b96023c63c85f50909023e04e8abc801300248f180bd1a3208d40098d1700ce12540618d0d0006311c689806d011e0f2c0bd408f8006311c07891e31a160a2c824806d15a201e4683801d007201340298253046e320468a8cd901be11ac0d6808e818702f400491e30be608d205ec0c3001202f46ce800318be03c48f18d851bc201b43288ad100f234d413b804f009a45740298253198a32540818dda817b000c05e8c5e8187002403681ef02f607bc078817706fe00248f180c3089606a4036860f0c46194432783bd07962b4403c8277009e01348ae830904120dcc18692170e2e1ebc0828da91996327c81a8195117504169248db91aa2071c082423780da0ca40aa420983de0024101c06d01e201e400f82a5041107be0bb837f018600248f181ef0405081e0e581f883df07bc00442038006194463c911f040507be8f181ef01d602140018c5700da194432782a503f2072c625827704a627c481f902c83f30a9489841ef8006315c63486510c9e09e461d845504aa40a44fa89f1090a117a0bbc0c3001201b48f1800318a603c46c58d7f0ca22b4403c8277009e01348ae80531972322c81a8d870207121c0ca846b1179030e00485f30186040c05ec29700da496c05e4103800631a49248c78818703d400491e300da000c62987c90012000c8f18c53018603d414b8651020600248f18c8b0006314c6c5860f0c4619441e48d83018634a418180bd009e45740298cb91b0e121c0ca82ef08d62332081c27b059d03f601a8400818701b43f740bd81ea4462011c1cb03e5004e25892668013004c0048d19004602f411a80030186311a05ec003188e03c468480691a26433c05e823b208102f6259858f0b26143c2ca8d0d2052346c073848d0006311c07880650106344c1de81b715a2341c10880bd035a33648b38a871a2d02f60018c47218a08dc128915f1901008e0048d190106004c6898d09219e008c6868003188e19443278ad10186341c68582770422094c51840239a2601cc68680651a3e1a940018c4700d20ef45688d07042208dc0118c808013004c32880091bc203f488f80bc81fb35846ce800318be01a405e928d01fa1fbc69a40fd8966164c287858f0b2a039c246806500fe03f40d38cef22ce2a1c6ef40fd8422039c141806508c61a5c3d685eb0dd60a8491f82b8817b35846f585671b3a000c62f8ad11a6a08440618d9d1a6a19446c2827704a624fa04ec10307322b2a004c013013a448404e8013000600246348e191c2e1974061800318d22b440bb400981fa0274009800303f202f400481ef18ea030e07880690112193c56880c300f107be24c90cf0352159c32e887102f601fc00181ef01d606ec0e081930346165461f858301fe1db40c1871f0d7107be43781ef2376032c06281c10d3a16543c787670b05080e0018c53205a468463a40bd817a0aca0fcd0cf035201fc00186230c2e31e46dc8d7b1c5601a40788065217a159c1f38ad1061a0cfc6a89041038a08440e0819303fe1654369876b0d6e1da40c1858101f64a8a07ec09d0026433c0d4807f00060ef407e8c691ada36a470b806915a2019485e8d41042208dc0118c9e82ef35046d486510c9e362c13b837f248903f600983cb077a0274001800901fa05dc6278d7900d2159c32e886f004607e20bbc0fd017a0ef403281f9082e000c0bb902d18ea1974101820700de0224001860f0c46193c310815502b600c40838529049a30fc284826717760c240938a9a84070dac4d991fd236d07e624c80bd0112433c0d4807f0ca2193c0f780d3019607e4568827d0406093211bc25901be43120fcc003205a31d48dd865d018a1a743c7871b0ece0e9c8e0830d0a1e056c10340fd817a0ef486781a900fe000c63c8e2b00d22b4485e80fd0046329207ecd5101be096411b40bd8112000c3278c5701e22b4405e80c3803e013468e824c817b000c81b8c568013004c04e800305660ad405e8c4f1aaa35e422b84270012468205ec013013a0acc15a84990c46185c06180bd067e105c10340bd8932030c0758085013a004c154864f00d6036405e81f906fe172c22b8009165502f60018c53017a128c22b40c380ca004c159809d219e06a403f800301fa109c6458c53017a037c22b84a30186031215ac0030ca2193c63c8d95195a38ac568856704ee354412989f08567000c62b8d7f085e115a11bcd7b1aa2019410890c483df0224328864f21b2092a082c37f00fe1b74924823704aa329204ec6510026027404482a10c9e092c12781cd04fa03ac013801f219e06a403f810501b2129c258914b03de427c32782a10112093c0e6824b04a2000c6278931236e46020f7c003213e315a07ec01301fa109c0f7842f080903f632882790c46185c19f800318a635fc6aa8d9319c6159c18b83a913c5027600990cf035201fc001809d18d235b46c580650392) (ReplayFast.packedGroup 6 0x125c34c4c87851e06c48aa4c8181c603947d545858b2e161263fc389031d31e60e6824698eb2f4c3328b5698e3104401b4c5780d6315a4f1c4e913c531b62d685ba98d3310c06c80870721319623484671d39317e3a787868323064462f815d02d63dd42e58f5898bf317c0b28f0b0b963c5262fcf2b0b963ce262dcea502ca3a3262bc06f0a75314e07b80eb1d45313e01d84690131312e02d81408d1b1a3404b4c4788923b2a0c0c1a702020602621c089053e036261fce4f0b96392a61dc05f006d2f6e16385db014209e211cc281038e094c11c4b6387120a7c1d94461871211825b0c27101da02b259dc3ab05c60e2a595c5ab0b712ca6270854709f92c9e2f18770963f1dcc2dc41458212063a09fc145003a04fa58bc29f07712c4634f8786961b1a3c1784b0585ba0e4257fc74d0ee616dc30284fa95db0b741844ae78c8e0ce2570c66d0ba92ade2748456956b42448f64ab3896e15142d34ab18b021d0a543c3e90b6d2986161916e94b306d406c4a33826e0c22518c2c90bf927d616a838693e3073412449ed810602044f3c5ad0ba9278e09b845693b3138c2b749d1853e0e241dd49ad80ca1cc48a890a122aa00341004971810a4a5a4a1cb610b8924c602c80aa9223326c8cd9104919b460c39548c381ca03740718eec917b10241bec37d00ed22ee031851b0d7a41340a8489b8c5e07d2449c0df08d6011c04d4871809a02aa437c10f02a9216e2ed84869057017c0f981f1006a04dc200482783e207cc16f8304904b1a0c03b47d981ea1f648a1482380fe019414781a9218d202e1e381c08fdf00fc03b47eb8b6a18aa2f7c5ef0ca91f661e4910703460154138826d0eda1f2e316865483231f2c0ae81908f973c440b28f368f9302140d247c7859e0f862ec865487bf0f841ef862a8f6b1ccc20347b181020a2c87647218e420e023d7c6a90ec215a23d6c299059d1e9e27185688f4343540ff479f85b60c0a3cec4af02ed1e6e186837907751e6601581548f2f1a2c3cac5e109811e4e2fc86548f23007481b478f803640da3c4c29907860c9c1d947838eea0eda3bec06b01b11dde1bf81a903011dd61dc82e307211dbe2ec827a87830a641e0476d827a051408583028ed7157427487068ed30f3c20347678a1e055a3b2c5d70ca9082603582088eb70a9c81f475385aa0e023a4c46d01311cfe17d81f48e7b03ac0dd45f78bee195239cc0cb076d1cb634c86a10d061ccc3964735a08e07ca396c0770e53001c20347258a360542390c6970af51c7e1bc83b28e3b4354261471ba34e01da38cc50b0de91c5e077847d01591ba637486888e270f6c1ec862a84e7015c139847f01591c260d586988e0b013c81b46ff8dca055a376c051206d1ba637882b883df01540f746e58c8e0cda370c2730ca90cf60198156866b0cd430e833c8dbf453420446dd80ca274236cc06515c11b4e07384bc830b0a0c0c2467b80ce19ea367c08123991b2e07284ba8d93020c92746c781063802362c49f23811b0e03391c48d7b125c89d46b780b6415a35ac64f20c11ac603e92868d5f000c816407780c201da0c0c07f030107fe03281fe813701f404d4239810208e20c1c07f0305061e03f81868817019c205440980ce102204bc07d012d114e0418452880f019c203440f80ce103a206c06708190816032820484030194100415180c60542228c08308a1026603e8098847b020411e46ad80d64502354c7a70f311a9e3d3875a8d4b1e9c382469f8f4e1dd234ec7b10dc91a6e3d886bc802f1e8400b46998f5a48f2283c7ad0a0d1a5e39087128d1f1c8437f46878e421ba233ec7210d8919e639086ae8ceb1dbc3b246738ede1d4a338c76f0e7d19be3b786c28cdb1e4c3c4460b8f261cf22fac7930eed142e3da850a8bd31ed43c145e38f6a1df22f0c71f0e91170e3b587908b0f1e3c3b345098f5e14222c0c7af0e4915f63d786c88af71e7c30545418f3a182a286c79b0c15142e3ca860a802f19d400b45098ce2005a283c66d002d0e8e1bf81a905160e8a261c0650d8d118e044906688c3022483440b1810a02c2056c08501590c1e3178306861318bc184445d8116117222fc08b08c1083e036820e841b01b4106424f8112093a123c089048d0926044824884970224125424d811209321c6c64f0719115e316850882b701ac0ad40ab810a02aa054c085015102be04280ae82b301ac0ac415780d6055a22ac62d0a19113e3168506889b18b428543058c5e0c12185c62f06150c0e31783028727193c1c9438f8c9e0e3a1c5c64f0715112e043901a8317021c0c5418f810e063a05ec4410179023e044808e80e706a403944398006465a217c62f2095109e0369016882b000c63a4405800631c21f3c00318d90ea60018c688733000c62d42ef8006315a15fc00318a50ad60018c4e8567000c6254267800630fa11dc003187508de0018c46846b000c62f41ef834607ba104c2a7236907be075808501564074054415580d605520c6c06b031906fe2ed8480820b01fc082419182d63dc20bdc5a1037d05de0378414820b061c11e882b0d69040e3b5871c818b085c10d8e7881871c7c39c40bda1d2002203cc4d10901002603c8009010e000c3278191004a00748548c6918be020c871819d032644243e5800318ae310c8dd8c3b187e0a1403181ad0086)))) (q (q (ReplayFast.packedGroup 6 0x3a44384de1839a07ca228c3d108ce114268eca590b12055a231c1d308c52346255858e918b043c86048b19162234445c81e5118923460f081e311a122c645388b103ce22a23e3c0f50f8d187e01083d71a3a0b6c6a646118c32184430f86252136377e14b91309bb701640544ab19c7e058c789458188da011c070848f079e2ac43b4872b22a216043a283f10aaa12ea558c46d008e03842a5854f07e22ac425d410180fe04040d390ea9baf152c2a78551177d35462e08d509ba7184c30685429b8f067c0554dc589c613ea6acc1c51ab1167e2cf858a994308943718ca09b830c345b14dbd80d601bc29d80d50b1d36e6811844c9b6b096404d4db1838a07fa6d6c7550d1e0be26d4d0dd001136960e486dc9b43079c6cec2f91b3333642de4d95851245a26acc2111ab1364e01280190c5e18b40a04d91817a0ea243ec661103921e643c866110f93636326850b0f45362e31286190a7d362633188a0905f206c4174d878dee0be26c2c5db014e12223f8c7f11002079c44048bd802a001445e4d7f8b5616da6bdc68321e6101a466c8cd01311c6638c82f09af333642db4d758422085473d4d7182fe2caa6b6c2d303ca16ac5958643219935a610290d702a1359609391ed0dfa19cc6754d61843208547d24d5985061b7233dc67b0401355612782e30719354614882009a9b113c0a04d4589761c6e38d87449a7b03340e04d35819a032c2f54d2d87ae11720c3c567030d34960d3810102a1347e075819f0151347627783e587ca18aa68dc289040933fe0d0814499c70d8c1ac895898af157c2d38c57099133163368762961b17a437a4a8382ae0cfa3d5c68f0f561932423c8470242049c47d484791a2048c541483380da44c401680d8905302543cc481b8c9e1952407c4e9101b191c31547ff8b5a16da3fac6010c0633fa3f6c6710ef11f4632385388f830b8409883088f7716b43b885e90b9d1ee62ed80a704f11e660cd875d09fd027600e809c8887016405843119f923f642e58fe0845f16b4115c5b902ff2c343bd417d8faa01ee3dd807b10662034067802d041e1f441a9817d03fa20a20bec7ed010a006c044802d1f923b7c12b81f31f21024e2e58fd08123048c675407b8ffe33bc3dd880f10363314423886d0fea1ee4045808500f6006c044802d010e221418887c1034a04dc40281f703ce0d1c7bd8ed11f623e7c0be817f01260244115822f08850c464238799019e0214043809502f23aac763831107763b22662c62d0ec9206e40d808b010a175c268848490371e643dd87ff101e206c3f0884710ae1fd4017801b005a221420081f307da078c65acfaf1e960c4c7ca487783c616f2427c84f1d76119c75b484f88d211ac7b6481b819e00b4107480f90361ffe65a87bb1a36199c3ff8cc50cc221fc3dd87990cc23464439884b02f2033c042802d010e02541078ec71d560c4c76047ff836e203c3ff884e90eb0fb42a0c54110c719cc27d484f836e213c2ab880f05ae18e40428087034a046c43a8877109e16b443184e309fa19cc2a047ff836e021404381a5026e0d543ff801b011200b443a81f703ce3e7c11988768f77338c3dd87d51a3719843fc4d198bae3462689c561089d33ce2dc8cd98bea1bea3eac08501120b2466c47d385a641e23e7c2d305e51eee67187bb0cc220da222c55b156d110e221844521d51e3e063878e8f771e64671825100360f241e290390f761f3c68e8d1f19e51f3e067802d041e02240438f3d1f023e147c38e51062e1f3a3ddc01b20720f141e487d5019e00b410780891a36349468987bb1a5a398c10f8fc68f771eec0bc87d29a5b08541088e709a27033c016820f01123e347ce8d131cae1f3e10c87ce9a4b006c0168d2184a207ca68dc3c507920944042837f1a42347c68d4d2184ae094c7754d1f803600b40f94d1d810a021c12b82531d89346e76982551f4d3466045808509a6121268ac1e3199533be067808b077600223eac1b7018e006c81b80cf005a083c67783c9078a199c40787d51a2a078c43a4d158112345268bc4490b9d34566798d1306fe3e4c72e82191f4d344e7d08f45062e3e32686c0850056006c043814103491ff622485688f7f155484747bd8f7a048c09087fc8f7b1ef409387be863b191418e4ceb89c2152c27e4ce39066338c67587c102f221b2685c645029e152c091851d20f613f2675ccef19d61fd40458085005e006c0448087034a0f141b980090c5e04dc32a885710da175c4428401108e22641f6823308923fc2684c5ad0466341622485d49a07138c2aa812719ff13f467dc2f319ef1a3c3aa4cf3810a02240438ebf1eee09547bc4cef810a021c86d81a499d7021404483c904e9338e00d802d19c609440f98ceb19c61f840438cef078a3df2677c1e3110933ae675881a99c7206c16b87f519c633ae1ce88a499cf139c26c4ce3810a02241c1870d0d3e0f2413a81dd110a332c44c4ce1913609ea66cc5d904f11c3e336870e99af17d42db4cd583c62caa665c5ad0b71332679981951df1331633087c4997b18bc32a4cb98aea15aa65ac661103d32b614e8ca983a644c2652c2972265076e02c80ac83b307640ed862a994718ac0ed83909943020414091f8993f16842c84c9580ca07142834c9381ea0f241674c8f89320f4c2e0840e881b17042064c8b8106) (q (ReplayFast.packedGroup 6 0x436678990d8a2cf1dc42f4911ea2cb118c7115163827e32ba8b0c5ad19e5457e5b684d30b4e15148ac84fd09c2157c5ad51598ea21d542fa867d22b231b21abc357139d33ee67d8e20a2bb1994617515b8bba3df67be85ce9f1716b40948cf31f160be41af896aa2b3066c1f4808d0911455e26985a6a2a7095c4f3434385a60d0c0f382f0a29f11c43f685baa29b17d43ff514b88e21fb43ff514580ae02c2115c3490455450e1a4817f82fe37e28a0c2d306920bc289dc8d90cc2235a1f2c3e307c944d65288663147944be528911f149144b60f28940a24b1bf43378196a247079c87ac3ed21e944465a78b9f167616b40f38cf3222135e633086690252282c5228a13167616b41f689eb1af23e2a890c5490aa62f82884c0d7019a442288fc5af0bbe173a88ec09508e13c2e3338f0aa23719845e84f138cce3c4a88cc68f05ed44465098acb03ce0b4c17b510f9732198c5d4510d985e198c60b510b85c60eac1c65109859e3e9a881c057015543fe66c82f695672acc80bc669202d43de3bc877b0d1e19cc87b82f69ef30d6c7bc50f78c1213fa280c6730a0143d66fc87ed08e13cae79590f18cc6199c5e950ed8cc6308286fc345130d2dae3338b6a956724bc33288ec88df1e1c3c5874f0ce21404559846ea1bb2d343328ba89f2719843348b4f1f262dd286cc92f0cc6246286acaaf0cc62a7a7d3c4a11f4d43460f28b2aa19f305c2a38beea1970fb48324f9387da3e4a851c477217e206c30a8391214606ea864c61510351dd60c58774a18f05cc2b650bf8c9e0b2413b82791f521b848828615006642f60c58390a1770a9c2fe50b981164064227845707ae04bc01b50ab8af215a2854c69f18d9429e88284a109113aee045803702763aea851c18b019a00cc882509f8aee2f5a834c01d03153e363c3869f0ffd317e084813a96cf0fec09d844c88ef11dc0538b6720ce429483481a496cf09045a9c47516da134c6c284310b4d1c4638886650cc22d92388cb670cd2304a2e9c711070d11de62f929908ee174c7c68b528ba711dc11484410ba53e3626985fd059606ea23bd29901160b245188fa908ee44147c6905704f9317e62f8fab1eeb427c3328f74a13f2d643348bd298bf08a42208fab0ba741e45b684d30b4e151484885d30cca19a46098c2f18be24ba2e9d09f0cc223b45b281290ba5427e4778b6716ea317e09484e318be279a848d1930cca472a5b6cb6d2117199c334866116dd2db65b686650cd630925b6cb810cc62db22e9c4e309fa1d443a5866d2106174c32b8568a0f341e4842c6691d9541e6557866514e941a6625814104fa007c14a824ea0cf00c4019824f01ae4412830c66d13cd415e01081f4a097046c1794fb180523ec2277c4ef006d11d682582c908ea3ea40149104a0ab05cc4ec504d86ee34ba825c08b095a441401483d7254236127d8c0d5220911d6053808b059228c47d484751f61412627f90418ce61de281fc10f031540f63d286f70e9a0bcc30484fc98bf317c27e503b8d76066a81ac92d17a22734619903515f204a40fe8f18a06b48344e64bab8aea15dc5d5502fa07a18aa816c4e313b2421427d4f938b5a3e4c2db4be38af22f8a80dc12311ad405e33088ee9fe3039c9594fd189a62442570cae10ec53eae120808b05923ea4882802907ae3eac7d8d2a109113eae1648fa90116028406c4fa9898e3e9e25685fc9f4b0a7c52c4fa1858e09f27cfc4d11b093e76332866916893e564fa909123b53e4e58885d49f1b009c0e68a6104f92d4e5a986650cd62f025a9cb530cc62d627accf59154219945374f8b86921f3a7c3d1d715593e1660c8661182d3e0659a866116652dae3348b6a9efb2c442dc4f7986922b0a7bbd07505f13dd63308b569ee32a2c3308a889edb19845ba4f598cd6198c53b4f3d83a60a741274f398212050a79bc9030cc22402795cbbf1e2b19845e04f138cc2246a788ca9f1e1719845504ef98c120bca776c6330c722972775c5530a8e2a4a769ca751d97198453b4ec981a619526a2c0e51a891ec60d487b099c3194c6704ec781ce0af2643c065190d16162488584917706bc45d4db589261b4a0c2c0e30309202e07a880a808b01146da4d61843635820c3c1ab030d338e1b38ce2901f18b4407440d893a10323a4c0e10e91342e14c929c8d9f138468546c985161b3a363c4990d911b1624a86c68d8706c4362428d851a1b0a35ec0670d79114624684509b7b11146de46b181ba1ac2069c0d300d600a406a910500da461c0044ec585ba0e2a677c64f19dd397623d826b1cb93b062ec85d71d820334056802108bd3b062eb8c9a9cbb397475580ac9d770f5c2264eab803e008412480d708b939e62e0867a9cbf01fc04089f49cbb032c0668249006a1172728c4b305420362727ce4f1cbe08647d44e4f8422085473c4e4b81d602b271fc1e704bd38e62b085a69c57072c1074e2385c60cda710c12719d538762ae844e9c330a5c1064e1583c6089c59587730dad3846018801d03e9383e0e5820a9c1b038c33d4e078c520cea701c3c506e922f616e838c81df03bc057467b917a19ea700c1c5042607fa68dc1c91a3537fe02d81429bf30fb46364cc999923e2a6fac6410c6e18f461a4df182da38e26f6c39104c61ad26f5cbcb07da2e826f4c52d2145379608b90a490e3) (ReplayFast.packedGroup 6 0x175c23a4565996a050c64d845f01ae033425084ad006a00cc0108a3103ee09240568f710aca2f4c5e28b85143e079c79581b71202025476d86571db9159625084ad16763dc40668a31015a07dc3308f2b17762f1c5c38a2115aa06dc2d681e705a60d2431c818b12060bc404a86f51d7e3b6c2b2850a942b139c50a4a318bb228c265ac1431ee92ab62ee82ab0bf924de0f28d2e90c7218c3bc446f89c60b3e2708bdc8463079c0f28936845b199c3348b6882870b3c2eb8c9b1f4a176406b845f006a092401081f707ae00cc045822d1f0e42440db8b3b0316050c0aa9077078a083c5568661139629346158ba515ee07841f68cb4845b0b3c2eb8c9b1f4a176406b845f006a092401081f707ae00cc760808b088208b411886610cca35e42d68f07036e2cec0c5839105a211bc0f385b90ee21dec2f4868f223e0bc41a38af288df284409383ed08dd3c1e86e8a0907da079c0a081271e3d35e65218b9d16e606dc59d818b02862484577884720ee02541a3903484630b3c2ec8ec10bae3e94116866120f2428c53c8aa313ba2a640db809507da138c80d8798845b326c25085a70a8a035c22f8035049200840fb83d7079a00cc245905b011611047db90551af2079c78c81b71676062c0a18155024e3c7c7488f211e463c5c78d8f0707de0384033822d0462040278cc7750e2205040d28173205a0fb478c90dc9af329443348d791fa141566178a45173e19a45ba81b71676248c0c5814315e2211c04a9077069240d61e28e989fa3282c0db88c89f6f29ec55289df15360fb427184fb0ea217d4305c60b0cda37e48a984709f4b205416785d90bae3e9268fcc2f0b33199c60c42cf8b320b3c68f8fb7212219840db892a9f77049c27e4fb7925a3df60db90909a3f0b3c40a4477868a0bc2167c59908ee3df44328fb71a3e035c0668fa7059e3ee60db8fd09f6f3df40458c9b08be035c7d38035006600841eb824903ee3edc7dd90351f722cec0db88b111b623d448989211bf20b4c31f84e30b5a43327dcd0350cca193c50490dd1f722dca81ac64f175230bc7dc8a509f7719847dd81b7031622c447b8923116e41dc1f6835f07863eba7ddc6690cc2193c5058b4f16ea3ee61f681e71a6e19527dbd079036e44ea7becfa509a2193c32a8b5316da11047be85dd0bfa07c47db9135221a079c6a5859b1a853ede162864f0caa022c22086610cce306460189bb147e079c1af8ccb1a5e1dc41e1908320aa41da7becfb7226a3df48864fb78cc2199c60c8f7d147d3e965a98b6d1936117c06b84a1095a00d401083d703ee092459d8fa5226a443c88683ed03ce3edc7dd8fb90b37166c32b8c249f4b19843338c19180626ec5758a3f173616b41f684e310ee0b4c31c90cc96a73c2c86a44778b3211dc16182c90e222db427188651566169c2a28b531f4a437481a90f5985e43b63328b729f4b19843348b75206a2d3a23bcfa708ee326a432c4a110c9347e7d8808b220a244401080eb1036347c054861507223e941c650a391ae19940db8a74a0d30fb457f503587da3e4e8a6875109f53c963c1907688eb1ee4120847488ef428c23b87b89e3319a45a74815902a198487645998b323c9478c81931f0e04a481a86610cc629346158c211fa2326c22f8f93174940d62cc8f251e323e1c0948193185a293c61b866718463f4464d845f174e3e4e066803300420f5c1f68095015e050c74e4f258326428c64d84a1095a28c478cc59921212ab681a8aac8b33064c7c98f2520d23f4478c90f50b3211043319135221a079c2d68c1d22ce16e22ccc1931f263c948348fd11e3243d40948441182644d48868c2503ce16b42cc85b8a193008481b459989c61dc43bc90830ce615a42cc84fca0d33e4c7928f1921ea41a4332812916e628240f3915ea0d33e4c7928f1921ea1344094871116da30bc52884e303ce169c2a2915909f93e4e79281931936117c06b8035006609240c590c89f17033406b82ce9e7302540cd4f259e3243d40c990a3193612842568a311e72199486e89871e4a2dca79cd0dd139e30bc792c3ed03ca45f278cd0f503263e4c88891091fa2199c3308a3f088230642d681e722b6306451f81e70252064c82d8f8b1676442c6568c1f20d23ce40f88f191e4a1704790510982521c445b684e309a6169c2a284fd0eaa19f40cd808d22122442888c6690cc204a40c984411936117c06b80cd006a00cc01080af03ee09240a18d79222202548918e9103c2270a7c9c1930882428c64d845f01ae1284256803314621dd41148f929fa3022c7e8881b01ae3ea430a83c720ee0e2c0c580310491462e07580a8a17b0b8c85e50f5832643d48c590a3231a41e40c984ad1fa243528c9c12309f93f4688280211fa206e4054518d954607c455789dd12b2078c40d8d4b0cae353a8c5c1931936117c06b84a1095a00d4019818b23160924864d0c90721462e5189078a1eb064c330907921ea428c4ef881b154a04fc09181f112b6078c65750f58882326c53d84a1095a28c44ef895b012a2a940f190f48eeb062c3ba838ea30b08a44f3517f91ee198447a517d825243dc63645018a021de2897c3ed0ffd11be897846f226945ee0f28948a2ef284c3308a10a2eb0fb42db517394f6198453c4f7d8b5a079c7be517185a6190c285516f85a60bc28b4ccd905f1))) (q (ReplayFast.packedGroup 6 0x199c65c864f0c163b5c2bd84e916da47941d58b3b0c8e203c82a82290b520d04331860b0c5a2abc61b917b1e9e1e1c2ea84491e46443a8f2c66309d22bec5578c3714a20b4c1a385ad03ce0bc437d85f50b7647261f48e1c86af0d5c5c04f4f8d3e1be417c82f10236181c8f2844c8af73b5c5b6857b221605cc3318bfb14a230d48e487610d3e33544e7457b8cc63b5c65c91090af605cc7a7817317f647243b091e71f6e2bda8f3c4e70b5a47a457d4f9b845234127a7ca5b1f6e2a4a2bdc6b5072216345fd8aaf186e294457d84630ae6139c2d681e705a619140ac8f9b0af63d3c347831305e1470e2a283e908a9463685f915f99c629d265cccb90cce198c8af456d98da11243b890830ad9457e09b83090d6a05cc1828b6d06d6304c57d8fb717f6456e2ae8ab69973199c305d10d197228f43058a9f03ce30842d68c251e562db48af915b15d2442c0b9921b167608a41d58a3d153e079c610860d20aa0d040f88d33024e196417c8b0d23c1456e169863f1a0715ec34782f1068a26e265cd13516da3cac3058b53102a198c0f38edd1a062bec885817322b6443c8e18cb8a2b7442c5a98f2303e2049c0ce8cae9a073b743058b531a063caa305cf2b0c5e205489a85ad23ce3c8c5cc83ed237e11248ad81730c1646328f3c2dd102a18bc795866318263c8c8f38ba8a4373c8c5cc918d2387470c6fc52198bae122289dc2dd22122cec1d5836b08c64154323913aa42f45b425d460b8ec21d8c34f860aa2b70b748af8c2107221ad411483090baa046c3c3874f22b548561f68df9208237127c6cf8d23c132861408ca09b1b0b4c1a48d8c8e330b4c1a487188a3b191428e521199ee13fa907d1c318d9468e8d186f4a41b139c28ec14f0a3947de8fb8c22a2f7079c8bd520b89c216b42a05209a08237e2903ccd918d9147628e856aa40b13841f6854b1f25480e8208c6c8d031a043b8486387da13844318df8a0ab0b8c82a8e22a3ef300c5cd902d178144260189108a3e7079c169850b23e31dc466551e985a61914354517ba2f6277a8f3c555205947961f485baa3c316b42e851d983ce097c8ea8cca9947193c6518fb8a3af097c8eac6870ef5474e825921ea3a3079c11751cd83fa1712792c14f0c8a139c2b991c90a3b3c9428e43e5895a0f9488244c5898a4a828e5ccc50b9d471e27f90410ffd340e16983471a0546160f3916ea05b11241f68dc5205a1d440b9866d230a0e428e2c5b7148f16ac5234fb789ce15cc7db91c8a387420c3b851c1a08216f28dfcc030cc23b728dec53d0a7e12bc2c751bb86ea0c128dac055028146ce2708540a35b3c9480a51ab8956326a8d4c44107d212028d1d0830ad511de16981e108ed468672580590349466e273857320d9465e2319195864a0e2a58bc391162e0e3267dc12719f51c8e255845c8a0f141c39183f2a31b2e648af8c0109b23082725ce4b034932e665c89d91752112461b4cb989c632e28bec35512960d945295167a0b614e28b2c559178140ae857902aa2bf30042718bbea2b713fc5df515989aa12128a9c087005a3ee285fc36106b242fa8a6cf611d0205747984143828601e257ac6330c7218d457a4823862e208a89dc3ab02ae0cd2546ca8d153615cc54a4a8d8aee15d4546512d94ee0d944ad5123871a0e3c04482eaa223021c044838ea21306247dc50df819a162a175c2e905d600da3e4c0870f9143560aa8542a17f437c56250a7803e02b2243d0a7090d2b5e31b863915ad412e26f860920961132541c3ab05c62a0a85ec1730add42ae27390aaa13f2cec1d591649f6f1d84353906c9f630f5c22f4f258d4e1d8275dc0550151347e04581430c5a3ec47db8fa50aca326c22f80d7006a00cc01083e307ae3aec1248d1f089a06747924fb7845620527d5c575213d166e0f3912c8457050c316864f01163ec41158fa51936117c06b8035006600841f183d71a3e3edc75d422b96a63eac64d84ad094208ac5188b6c84573eac22f83e3004200d464d80d704563ec40a184410492166c85c910d16da44d459d81e71dba16b485e866315f60b4c75f855d0ec240545fd50bd8b5a2ba423a82d31d7e1e1a76ecc011daf198c609459b9f56117c010803503ee326c06680ad095a1284115910d221e436489a809503ce3b6c76e859b1dad428e0198021027541de2bc857517cd08ae7d5845f07c60084019803504563ec40a190771a3e2d4a83bc22b20f14156231838aa06b0b8c85e810907213ee61c8838d053e0922115cfb102863ee47d2845f006a00cc01083e30456347e0db8eba84573e9422f80351936035c25084ad1462092459d80211f6208ac85c85450cc2199c68f8a3f15d6079c16983491fa318e43d582f084573e9464d84a1095a28c422f803501ae0924019818b22160e4416886610cce347c51f8aeb0b5a079c1154fb99f56117c1eb83e3006a326c06b81430c5a193c0458ec11f6f11340ce86550bb209247924fab82863e963168f238bae206a790c57917c13c7e3318c1c9d7f1be434f82f71d7e16ea78dd0210c993c6626b8e389e2f2d3c04a8a0a9e0f45a46364ec1819a06ea75fc3e9023611326bcccf305f132d6316881a88eb309488f8c1c8287050c23a8bcf08ea050c88d45658bb2206a23accb5028615942eb84751f723caa23ac5d708ea3eac85f44758592) (q (ReplayFast.packedGroup 6 0x324c19d4a078aa22d424ffc54b16b51fc60c085450286175c2698f230b4e185458b819f08b312144888459208906060a181b7030113666cc82f086870d5452e418183020d0c1718a7314a50dc60aa853e8687060450383430c5a3c8c52989ff0cc219a4848871114162d3c55e81e708923f0435a84d90fe20dc41b0900689b305cc3168f23169e2d740ce84e708aa13641f4920e957b46ac1154a7386c219843349091158e29b67be8a0a94a7281c83c47f18c5a050c22284e914a50ec61fd84cf0e0e115427585a70346411424141f7845231d20c0ca07068618b44ff8f23030218a416882e905c6115c227811b026a0fa40fb8371231a3ed43f88a732172401c1d88a4d03ce2aaa1d8c4491532195c51a4181868618b40a18181088a13a41d88a538c8e067465143b18686050c0c08f79088906061a1862d02863c8c88489ff140e055c84890790b5a294c55f818108ae115455e84df07d205cc2dd877121061c442b585711e3106060a1859503260de40d1819d0d6a0e347dc8f7f1db23d341d88027006a0604536845f0d723f0c7e085e101c211a425f4abf828618b4791910902ae3de41b8918d08ae11547da84eb00be117c0fb8f19039a164c2598abe9ef3067458b4f1ba37210fa6c6d20f09b1294e52981e7227531d622085d498d3032c1dc4b479492079c5534ac383ce07944a34abf86e246347b0900b200e3fbc2e58af7029e2fda55ecfb9003e392a539ca1103ce29e2536c4cd09ba31a22e7c5ad0b9d294e1188a74940f050c0db834302860b7409b83090d6a05cc0ee89ff08ae115426f83e91e3215c42de8771210615ac38849ff868615840a149e188922e3a43ac57918e90d0e0a181b7068629cc16e82e3140e29cc17182dd0c2a0b441a185ad1eea19a4791887513fe138c6c689e1157a079c90a49ff93fe2afc5a381e7228521d65368a5314ce138c31c887494e742441a18669068629cc3308a0a94e70d0c7ba8ac302861c4483c8a7303ce3c8c2eb84d31e36431c1f484810456425c8a44ac38cd218bc7918a738cc21c448168b4e940f19a45398a071586079c7bc82d31fa136362d68d8c9efb0b4c8e84ed78f4a193263ac4e720d50d0e76b91c90c2a3c8c17182dd18ea41e41a187112386079c86383ed21b90d0e5268ba5181e2bdc5be83ed068633dc6e24cc589ce331276bc1431efa050c76b90ff036e41b4388902d0cca2d3287fc143036e3dd276bced721fe47260db8142a1ff424487f91c3941244ee3328a50a1ff050c2eb8f230c9e32f478d907903ce425a863d2031b89425e0a1855f1a8e067c35a50618c5e3c8a76bc1431dae06dc830506d982640b45d450619eea1c44848902d21b93e4e0f189ce9f0b27540f18950998b19146624ed7828606dc84881430c9e3b5c2eb8cbd1e3602343888ad720f219945048b5b03ce15e47c281730ad61d8434f8cca9f0b0e4411491d89e9f18f431f8adc9daf050c3278a510bae32f455781e71e36175c3278cbd1e46067c76b4f1b8bae134c242822b0956244276bcaaf17a6442435a8fb9003e05040938cae9d7f44fc3a14cc58b5a47ca28ec4e70a392b860668592942b138c50a4ad789c6139c5d847198aa22f820bfccc509b1050e0a1817f1f0915b63308c1882ff199c0bf44758a9a2eba0bfd10d0287205423a817f0b5a15b40a182e305a218a456b8661147e2bac0f383490c160fa4227855d0e31182e90382f088eb05fc2d6856d02860b741688629147a2a7c0f38ebf0f0e3e945cc8c01089211d20bfcad70c1615b40a182e30c2a0b443308f2b147e2bac79181e7069205fc5cd4ad782860b745a9456d8ada205232bc1e721fe31b22bdc0ff212d15b6333856d0c16050c17182dd23c915b62d6814305c60b442bd89e9145628d4322856c8af7050c16882dd05c616b430586290af6079c75f87610cc63b745fd90151f4a1124887457b94b62a4c3228a990adb15cc273921f0eb241b20a1c81502862db42b6857b0b5a195c3308ad709d246fc51f83611f4a079c7a78b9b0f0e11242ea822916762bac16982f10df617d48e48c6c95af195c33085ad0af6050c5b68ae115ae28fa570cb3b221608a40b98be9237e3e942738b9b08922b8426c4ad78ada079c32b85ad0af61c6656b866117d246fc57584e70e31340e1b983ca8caf16b40a1856d0af628f460081e71a0613a46128fa51732112432b8f4f06ba26e232bc7610f0e17542e782290cae431c1c84d038ada15ec51e81e7180216b45f384e71dae2ba43228d029daf15ec0a18b6d18022f9c2738b3b221608a40b98c2520ee3e942b58b990ec611248304d0385a6340a03cc5d707f601e20a1c8150c16050c541c5571e55050e5b685ad0c1615b4176857b2212198479591bf23ee28fc79184e303ce1834541814315d6363631c8d8c828718342eb83ab1676118c0f8833f1a8e14947c983e902852a0e3058be90c6e1c645758b3b08c62a0a65cc54917d115b62b68661197125961aa8964997315ec6118cb90ada15ec76b8aa10a8a15ec09b8ab70aa22fa276bc5ad197215b42bd8aa10af604dc1828309068207745b6913b15d618e478d85b8997315b42bd8bc1154218bc791855723ed15b62bd8c210c162a7c09b830903ba1ad40b98c01184a2db489d8fa515d22e648ad90771972470c2b64cb98c7e2f9c83b920c8af7) (ReplayFast.packedGroup 6 0x18bc62c8377071e06dc78a438f82d60584620816d18b204942ab862f06ee18b41c788cf14fe40fc0b48c4502f2297a1c7c62d02421984481412582d605b4316862f203624dc93a899d15122f140f28125247e06cc1c7928307921a4c6308c4903e2017c0fa8035039a1ee42004693a06e2b440298d36871f0ef4316862f15122f144ce81e524e6316462483c507923174349819f23fa31141c78c508d273154142862f0c5a2a245e2899d03ca31240f88251032630e406f809722521a4a939c41715a2320c21d84291a86160469d523f8c5e0ddc91f8c58926f18b431781b7250a0ddc27c8c59133a2a245e28ad1126d406e80d9272a50b18bc0db8377250736fc21a8c58a50310842d3484d8c5a49bc42641b5836a49de62b80d8a03718bc2ab8127203523e6316862f24ee155c47c812114f949fe050827ca4fb11e420051718b5645c2466c0e123ee11a4466527b883636fa93bc62f24ed49e60e68ee8a4db00bc9365277952618b45d8812912152efe48c8129177d49d63178555024e2a7a62bc58918ad49ce316862f1512048448052719202049c46b47bd823618b431787bca4df1834309806b00de14fa936c62d0ca6006c0458485080149ae3328bfaa4d3049c55351f38cc630d23dec7c90f79012602491f2a187039c861526785aa49961198386a39b190c8e6526383ca0d14169822e9f8b18b419d906d101e055a7d0c05501612dde16f8302960712cc7d0431b83fa0b5c18d4a05940a2ddc1198b029f7f3df41bb4fbd9f8a3efc2498fbc9f8b123c24e8fc4a4c342e41eb80088d03138c2d683ed0b6e1124340525d888a156c92dc05d089d49661ce82d707011ff627387fca4af42bc81981ed242938762748e1ca4ab134c24052538546083a73cc49d1cf1494606e8076a49f0a84127438f845205cc1bf838f1635493674e8e931d3e0b1e24e81c5079e0b1a925c9c112b2079c4a3524983c2078c551524786021ada922c20d22620cac84d52138cc226a215bd213056d490e87182368227044c0ac438385ae0e0a77dc493093a3bea861c28721863b1a920c0810502094c862523f81e2070291ec10f02ad48ee0278140a47312a41ee8176a46f07c401186dd85b60dac02d8304801f003c00a86dca46b0f5c39152338bb209da918c10702b148be152820ca45b04a43e746e981c61ba403b522b891a12f2914c1372129489e314861d0a79489650f8555147928662ac85571431488e1d783caa4434064227521d89e214fa90dc36b212948561b5879e922316b42fa866d122216e28b3d04522cd3ba602f8ee89c1b0a0c706520f80c24a22906d09b04151bce07382b9097a17843795207891e14543b4520381120a7406c51f7892a0f4c2034725835e1c928f9c3cf09f20fc28f4c0e300ed209610a8824a3cf058c7b94d899b1221e264ac2d50a15171e59385c6904b00fc64a8824a3cb1dcc3c28b2b122347840ee822904ed219664d85d710ca2442763c2871d8d216e053885a808b037c022461f820e055a1f1c3e30c3d0b1e2e086df1aa10b0616382c101b1476631b864ca31b1eac8f6517d85c20c1285dc29921751d76271812309fa1d7484c4fa185364a7204fc09f1f41457e0a9833aa287186c30e8118907b199441e48438cc219a44214fe789c613fa7d1c05d02812ed683b8bb5180137d664d8008962f37d458b4b0d84f609f4161824e92bf0da41aa895e88b311642d3425b8466096a11dc233212e2c342e840b785de02dc11d4ee98116450a76cced91fce3bbc12b8fac9db33b6412982591dd13b6676c82551f45164625285908d471ce43d640b78d4602dc12a82be8e93011c3a45153839a09328a6c15f229944ee330913a9c9b0d441ae8a5a95630b741824169a2160f1445e837282bf2ac40b4815f1c994526333836913753e561198f9493c32f744f08bf6a2870f5c01b513b86c20da44ad496586d22592896c2c904f9442615383baa1ff256c33089589f8303b47e050c7853e093a85cd105001140b61f1845c9feb055c19d4f339d023fd410c8fdc8af70a2c2bd4e5b854644c22bdc37f0af536668168a50901b0b6c40646ff8dfe0cd256bc365069e25aa167cad7059e2ee26b0cfa719352dfe6cc8f3292bb2c241198b7e872f25ac4bd839713110e6e1cd895d12bd338e6718e5b1ac23e4284bc1e123b541b619d906b822618aa555ca6304662aaa816cc3704662d12805c12d006d3f461ba83029f870b7c170803692db0b944b64fc19a6a17f238bc0590e2d3d3e29585210c552b161ab86611589338e7a78ce292db0b9c01b439b87360e744b64601a13a002227dc60109f52ed62bb8bdc97572eac5da4f7d86160c2416d83749ef32e6c2248c029e9f087c1088e669cef04dc1854a07801219524ffca0713fd0d6e80c8037025e115a1abce7706b60d5c5574e7797020d8453b435b86b644b26cccd991ecd2ed65d68579176936660ae8e8499c73f2c6b08e76958b457c671835d130d0d36562834d06c625a2562cac506a2261a68ec10b021a18aa651c6331e9d31d64dc8b5183fa307258bc63517e92afe8c68abd86c245f2539c3ad01b127fe4ff8b56940f155c5034a53803200a4034806f080210fa3f8c143036e06042a281430fe20b8c8a991090bae134c79185a70c1a06d422c819f07223ee41c68463048a009c3ad8d1d0bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71410982051d320c5c1e48e9b05321f1a197c0f1206e10d474e9285093a008421e8ea508761da4751915101ce1d1425e84c108ca183c2cb87231d4d05d69128ea901e210d474e83cf02ea4a1424e8c7d18f6101c39787310b0e42843698e97087a0c3c81c818d1d4a3a4400d830d0c8e38a406b87c7078e0f2474d8e9905263804749832f0c2218ac2978ea7036219742c24e2980d24a3c7148e93044a3a52369cea9093a4a1421a8e9d079e101c8a88745096e10f407386d31d4a130430785950b2e234475352858a1e4a140ba8e8ca50b145421e8ea4a507039403b527d84a6084415c527784160ca474c527587a60f4474f841d1d3936960408da4a4e7084410c8e911c5a48ae8f5922588763a8a8f5d08715a238b28e5c5c1093a45448c78409002a3542843c0e70522086473c4efb98fa31ec32a4e03995a3a5236fc155021e3a3c0d4828d9c063a6a112c4351d3a10a421d8e9f1df617041e786df051a0c340c641e98b820f3c24e840e838f071c12981e9044a2ad655a91ea9e8f0c0c84a8f3580b604f2758c923178e2ce43ae8c068a4f155c2ac8bbc8a3f149c28f862a9a1f14b4299909a94eb294451f85531441275689a866111db199c51f48bf917e095c1298eb0917f3ab412a8f4691732d5c476812914e91e5650c92248f07191c29e471b8e3622fc09388b88e37048409189d48ad3139c2b4460f8c1e3cd42358ea28c1f11b42338ea084cb039438d88ce80530b240148ce10c5e0b241bb908704ca10f46e6426584ca421c65f80690c1e0494287815719d214542898dc31ba212bc3ca42658c1e0992161c4b103f200d40bb42658c5a18bc91d40298c5e0b241bb802904ca183c316862f05960b0c16491b523962b144268d81010a01843be848b1a7a06ec2668193033e3724687878301ca03fc93950878c5e0b245624029a45603942ec8029007e18bc16582c904a20ddc5628d4f24ea025c34891a700ee08548438d5aa4eb064c0dd522b8c5e0b241bb8ac50bf637228cec667136921360ae8ce8805300a4164884d1a9d23f602f8400909b4674014884d04c623f43178e330c1e0b2c16182c904a249d4915846d126318bc498522b81ca18b431786b10d2a0ddc5628c4b245549d6072862d0c5e017c20084650d621a541bb8ac51f4648ae8e585e102ba12f4674848b0ef94676426860f059218b43178377158a312c8e58dc902d646746e64d4f8c5e0ddc5628c9092630ddc5628dbe909b0b24136c62f06ee2b1469740298052213493a826d04ca24c405385f30836353c69b49318052213493a826d04ca24c405280591a6e17cc6a7cd271a9e116c2498d3f07a24132498c02900de213425b82cb05861764055841b090212a44b840298be621341368d3b091e49d41328d270596353c01483571a7e172c1e9893108ca12d425e4931926210c40d18d4702d632ba1abc0590c5a48aa014c26d04ca349c6a7884d1a76123c25b9275010a0b2c16182c91a6e0f3c8268d3f06ae00a406a845d1b0a06ea1abc35709564a72826c467119e172c25ac743227e114a1abcd4f0c5e352c1ab8d331a16439468f84b486af18bc32e83572099213613682ab109949d613682ab01ca2132915c3d724f9233e233922a8fb318b407ec01f01f91e5631782cb0bb2298471480851c6609ea307c62f05920ddc31782c9158a49d4467801d004a00ac1658a610c1e039406e8dc91922131c0d180aa8c1f00940158a6124ea233c3178e111a5e00fc16582c904a2122c307862d0c5e04fc3ec81c1032632442ca84cd012e37243ca8694a4eb233c164862f158a0ddc8e585fb1b92039403080fb00560b2c161815d19d2043c3be8d0f091606ec0c981a504ca36043c192738f6236ea55fc62f06de2afc6e651cb8c5e0ddc5628cbea3271fb409248cf803a0b2c16491ca8fdb18b431787ed119e151c2a68a88919f1fb43179193119d1fb63f688cf0a92305c0f289b88fdb18b42a3854d0fd948fe6e1851b1ba14756317836f157e31628e5d03719c1464e2a48a9ea25345b425e5087995a329413d4ce18c5e0ddc5628c5891fb00d40108ce091a723f409388d2a037049c09188d89f0b04540c74f15929a08c44c14eff82f2421a773c449012a3bfa68bc5af1a2d1f2609b87c89cdf02547724e6389c2152427e4e5789c6464a416c233011602140448087012a3b9c761844902f220b2722c08501121dba719c01b005a07d2718c56108ad15a622491cb0ad138be042801b011200b40fa827498a331447188e2f04a638ca718c25504ae396261fcc3f1c892c1673185cb1cdd1af60448087160904ae35e812b030d31467188e5704b239c254ec27b01da02aa53fc66117e119fe317867e94bf09848ea85ba93b7276c5444a398cc22d724edc3ed14f123e60c988cc916303940718daa909b350c2fd8d2a8fdb2f140f2899c8f7b19845e347818cc2267a349c955153a078c4ed459b8b3628e40f089b488e711cc3f685bc8cff09b40f8438f8c0e0bc20b6c67f0f0104962a281250aae21342ac816b02da1ef431686530c5e0e3c20b8ad101e21a4c4678a5f108e23e493b81bb01ae22c4160827c916318b431788b102423e1252fc4170c5e06dc9428377192210ec21489379b9216046e148cf8c5a18bc5de899703ca2a02349c0f124e61a4a1c7c1250aae15640b5816d0c5a) (q (ReplayFast.packedGroup 6 0x3cc01580250186036406d80bf1d2602e424a81010cf638b2079c02b004a030c06c80b51d3602fc74980f31d3e10a4716821b04323a641048e9681e700ac01280c301b202d474d80bf1d26041475492731d2e03cc716821b1d32082619383c318d1041605f8e930be63a5c10c9290818702d474d80bf1d2601940878e8f022202e401580cd0916147c124858301863a7c0828ea9041212cc2568ea31d4e3a840d58c8b10cd041674a92731d2e0894716821b1d320e443c440c38b0602fc749851f04923a540e4848b016a3a6c032810f1d1e01fc05c80fb095e12a42588ea71d423aa40d585670b961a8408280c306f21b1c93a8e2d0436086474c87891d2d160e28f82491d2a043c74785831d3e12bc25484b11d4e3a8475485670b9626ba2c1c0bf1d26147c1248e95091602d474d8065021e3a3c03f80b901f6160c75484b3095a3a9c75081ab063247e488990a1030e1e6c26145838392122c0878e8f017235442e086d51b4a1ccc0d585831d4e0f4c2558ea08a3f4a8c75181010bf638b2124c48b016a3a6c05f8e93021e3a3c05c824903563a9c25984af02023aa474f8e2d0b8219ec10d8e99064e1b7a124cc7d18f6147c01980310492407422f45838916102228fc10f1d1e01fc05c848b017e3a4c03283192226147c754915522a203ec0188ea1049e0de40c38ea7095e3a7c2e083d30811147e07d8031096612b47538ea10a3e061a05ac10f1d1e044407d8031072a02d42c391130d8612cc25685831d4d1b0e2f580b48b073a840c3837f0b051ae625f8ea08c1f14d43be4587816a128c0878e8f035202fc749806500fe02e418c85851d4e161c247848d1d3e3a8429a92388b0f02d40878e8f035201fc05c80bf1d2601942518319005600942458c5301b11616248849b098b489474f44a3804a00ac06d92a301b2129c75140b5821e3a3c0d48395022203ec012802b00623aa426280db2546036475184a3094a128474f8ea71d4219742b380b50e6e1b142c1c60f1d2902d69518ea3094a3a9c2508ea10ace02d488985870306160c0c98595209d1316754810f1d1e06a405f8e9300ca01fc05c86b3063245542c391510d72143c262840d1d3d1316287810f1d1e06a4012802b0a6a14a47538ea50cba1b0c2c285671d463a84262845a8d73043c747807f017206a405f8e9300ca1acc35080c323f2428435c8ea7118a170474f923908423a8420d8ea30ace114474e48c5872a02fc7498111021e00c43078e951a360c340ad46b98d6600cc3ce86b91d3d0816102801508111ae60ad80bf1d261704032810f1d1e01fc05c81a923f242841ca8031061a346c6aa8e948d670444087849f093a12647538e9f1d42417c91c460f871a093a28fc379049d02e605c827f017f00c489840b99d260a3c74d82831d2e00ac05c80251a1502e674982831d2e0a3c74d827f21ca0a4475484ad1d4212c474f83d309663a9c012851f1d460a2474a82831d2e0a3c74d80bf017203ec019801d00560de417583891d1e159c0c386b30d72030c2288e9d1bda3a440e28017007e10d4716451f85223aa42538e28897f12b488244b5835e06ac0d88e8d1d1e3a6c0b788c51d31114e030859709224a8c34c87410d9612fc232845a83af055c74641d588a631f463d8d0f1d4e07540eb851f1d4a165c75481d31d2a106c74e905b092612dc750860f097e172c1e884b488a700d40bb92390efa122c2578ea11d523a9c2298e9303a63a542e584250852106c7528e2d1d3a31942cb83d1096a1b2a229c4af1d4e122c212842908363a947168e9d18ca165c1e880410d9635143a18215227e3a4422981cd255f172c74a4d258522146c2e08d24a55b124c1499154a55708648f444bfa54612dc750860f097d4aa61e183b8a54f17046568e92a54b428468d52a381ca4a42950c41b1d394a7e0208e9ca53717c475445fb81c617ec74b529783b2093a949c0e32523040471642759d2a3a4474b827504a624d2942c41f1d4547ae21380811d2935a681b8e2c8efb12c40bb420381ea1df20bac48d07a2114a080c4291d3e05d475491eb02ea3aa4080848f0be23a8a080c4351d3a080c74981751d521b4c942876902021cc474690a1031a0c346b481c503fe08448f5c5f31d2d35a65688e90802306b403183170016455489b918f00220812005c00b001a35a2829c0e704fe0a8c14f8e931d2a47ac9398e911b2a414c93e528d84fe0a5c14c8e931d36072418b8d25840a435c692528b9d1a4a261988e9aa0d70444835528782aa3a320e3c50f0a36071a926c1af03563a344378e8ea44b108475140f380d203cc06c50778cc241da903c2a503a609242b2924ea28f020414591549c530a0c1448e97228e3a52700c48f1953123474f92391d4130ee3898c3a8e5f05bc3974b63877e06b474c83291d191cbe2f28ea48da709fc14082831d2a32a474946119d2e087c0738287195a0ae41298e948afb03c46298e2d043e0cbe01f9282838f0564746410184063a4c1418067087a10d47528e9d079e059c74c8ad120723a4401c843b038a0844751848f01ce481c080872b0e623a3c8b5857d214207fc18683171d36071c1e28b631d29080e0ba82031d5105d62ee81751d1a18441978e968c2310d474e849d250a1da439890a101e20c3c81b8e91003e377c2018c7d18f63a4c92682910b82) (ReplayFast.packedGroup 6 0x40e0058ea701ae164a05ac00b1d4e02fc14e8e95010202e414b8e97252601d474682a31d3606b406b80fb0062172405a40c38956162a007c0250056036c95180d9094a3a8a005c00b1d26003c15180be801f002c749803102f63a6c06180f31d3e03ec03a8e8d001e1c9489c800b1d2606bc28d81031d1e045403180b9006244dc8a38e95053a04ac1078ea915ce197443040c381e63a7c07d80751d1a003c392913900163a4c0d780630186451c70140c382063a3c08b8c7d18f64a4c74b82972489003e0058e93061a00c4105400b80ea3a34005831703923a6a005c00f1d2e03cc74f81891d52170406180751d1a06bc28d80b901f60e4c00591368393003c74b80f31d3e062475485c1018601d4746830d06264aa474c40c381e63a7c03a8e8d01f60a5414c8e951d360c5c06187248313003c74b80751d1a06bc0798e9f0a36040c74780b901f60a6c251812b226e0c3418b8e9b078e03d41d98189037504ae01981c8801f4a4494980751d1a06bc0798e9f0a3602e40198219001e1704754812b0393020c35c412b80ea3a3405c81af02c63a640798e9f0a3603ec89b830d062e0a32007c9ad001e103a081c10302563aa4012802b0536128c94e812b1d5201d474681a700fe03cc74f80630172122c25684b30d423a8475387330391040e0958ea900ea3a340d3807f01e63a7c03180b91d2e4a4c10286a10e66040c25684b31d423a9c0e4c3d30a36101a081c12b1d523a5c081802b004a0722102ce97020604ac75480250056122c0e4cd3501b104662598c9e82074a4c0958ea902323a4c03a817322863a340798e9f01ae0a9c1508e9b1d2a0c5c081849b091e3a9c7518593222e13c433b412b82323a4c03a8e8d034e01fc0798e9f0172170424e812b03923a5c9498249040a38b418b83191d35072609580d701e63a7c08c8e930b8201d4746829505323a5474d81c9251a0c5c692850f0a2a08147538ea52546167c751412b81e63a7c08c8e930b8201d474680fb004a00ac1d283c101b64a8c949839301b23a8c74b8317062612942508e9b1d323a9c75083c30e3e04aa1e0c0f31d3e127408c8e930b8201d474681a700fe018c05c91f90d424284399820507823a5c9398d51002a053c20743c180ea3a3408c8e93040a0c4c74c83171d360e94954420581e63a7c24e80751d1a069c05c807f00c61a8439991f92142046474985c104090e960798e9f093a046474985c100ea3a340d3807f00c602e41868393074747e435090a10e6608121c9c0f31d3e01d474680fb004a00ac06d92a301b23a8c25284a11d4e22ec7504119806204640bdd2931bbe3a5a08cc173023200c405f829d05463a5474d925f020504660798e9f00ea009401580310916127424d8ea91d4e0a9410780d905ce04642788ae0820703cc74f80751d1a01fc0d380fb017244dc28a8ea50a363a9c03191f90206480487d87770746064c1de817a86330a6414f8e971d2a4a4c10c8da481f301d4746802500560f0407c8e9b251e0c5c74942759d46089663e8c7b0bed082610c92ab000a07fa0c3c52318b503ce03a81011c5a109462d40c3a1ae346a05ad25f226d01d605c80fb0066043c747807f016a030c03a8ea905360a9c15082a51d2e3a6c74a8e9325260dfc03280f31d3e183c75384bf1d42061c24b90ee81e7007405a80cb00ea3aa41528e9305363a5c05c90371c5a019494980c3021e3a3c03f80f30d0a480424a848f1d423a8c9559025253d03ce05a80751d520a6c1538111021e0a841c98e8f1d363a541bf801d01963a5c1528e9301e609d40e4803122d6348436440f3843235a203ac2090d9a02d40798e97052e3a4c032810f1d1e0a5474a81c9018601fc05c86b324020c6474f8d51044a01d47164319816a03cc74b82971d260194061810f1d1e01fc05c82090d66480495192248413043c74780b501e63a5c14c8e9b052a3a541bf82971d26072406b80b9006645ac11e85cb220a3a82079c0b501ae00cc01880f31d26082474f817702a6082a104c10f1d1e02d40798e9305463a6c14e8e9506fe030c949807f017208247168061093a0c646e580310a3e131474c83bf074a430c32e85839d4640a475344c58062131228fc22324ed1316194820a841302d4065879081e703cc10c9273098a38b2079d2930186043c747807f01e63a9c24f82091c5a0924262c4291d3d092694985c11ab248ac7484209818601940878e8f00fe02e48aa915123f242841048e9f0b82354436c8015061a103c287815a8413030c0878e8f00fe02e49078041254103ce0798493093a1312079d293018601940878e8f00fe02e48aa80b501ae00cc10491cb1d3d030e05a80d70196043c74780b90066009401580b3035606a47538e9b0eb6040468582a31d5238b474b8e930432082473c8e9e816b043c7478033018603cc74f80b503563a9c104c53502ed02d60798e9f016a3a840878e8f00fe044405c92390a52417c20d842108523a947538e9d1d46114c71640f384123aa4079802b004a030c06c80bf1d2602e406d8105820239e471640b584123aa424c802b004a030c06c80db016a3a6c05f8e9300ca043c747807f022202e407d81051d3e09240a9905f07763a9c1bc81ab21de061a124c1051d3e030c0198176820b082475480bf1d2617040824209818602d495a8e9a820b))) (q (ReplayFast.packedGroup 6 0x1c34190f31d2e01b47498283020238b410c910100163a8c2478407002a03cc0ff4007801605540808e2d1d2e01b4749821903a6143c00780db0192031c0058c7d18f60c3432380071d4e14bc2928ea5020a01dc74880410256411c61d8e9c800f0a0c0808e2d0432003c24d8c532506082400387b50da901b674b81d30a1e003c06d81011c5a0184005815506620ca474d8e99050a088c0368e9f01721a0c3978ea7093605ec629872d00024a0a05cc06d1d3e3a5c38a81011c5a002c0aa83291d32088c1988e9b077e0a14186800f01b6032c0308c7b22663a4405c8ea50bca3a9c24d817b24820e9c74a865d240e3aa205cc10102de38b2036c1011c5a002c0aa83291d32074c294816f1d49003e005800f1d3e054403684af1d4e06bc74680b902ad01b60a8800f1d3e01bc0368e93047a040471681171d1a06b40d78e9b1d4e310c74a80cf18b606142d08314822f074c05cc151001e3a7c0808e2d01723a340d781871d4d02e61128ea3022e003c74f806d1d2608f40808e2d0a5214d47528ea70b2e03e43a280b882a308947518117001e3a7c037823d00da3a4c14181011c5a0864949800b02a23a540c48e9d0082052c9078683010600348808ea103fe12a41868c4304c90626007841b1d3d054608b823d00da3a4c14181011c5a4a4c030808122aa0404716823d00da3a4c10c82251d46469c0a58e9d001e3a7c20c80f882970104941412b820238b4005816f02aa0c8c74c4117820238b408b8c5b001e3a7c0958ea709224a12095c00f1d3e148c942800f1951045e0078e9f0016055c29a85851d4d033e186800b02964a1a061c00b0a1e05340eb40b58b824a6a007c00f1d464a6c0808e2d047a01b4749828304324a4c73c407580c24554907872d231e00140a781fe801f01b474981011c5a08f4843800e80db05441528ea9047a01d4751829d1d2a02041518e9b04fe4a4c0808e2d03123a4403680b5022e3a7a05ac493252604047168e0f016a4a0c907868916c61bc476340b59c1e072c0808e2d0072010474e843103ea02d484a406d847a054413f829d1d2a01d47518081019e045c74f806d0185045e0808e2d03d2045c75340c39d3a0404716823d04463a649498151054a3aa414e8e9503123a4403a8ea30926035c0308403079e10fc70783291d1a04ac8a884070a1e146c64f8ea680eb054414e8e95054a3aa411e9293020238b40c48e9100ea088c74c8421086e02d474f4075853a3a5404082a31d360a94754827f252604047168421085a3a7c74e849d079e010403b920f0d0606c487980751d4e101c75085a30a1e030a0c4c03f043e01dc34486f103a901b603681011c5a002c63e8c7b043e088c7488e990396383c195805f0e7e30ea0a8c06d047a040471681511d4644f475081c71d3e062408ac21f0229071e0a8922483130544751806d03123a9c252920301b23a542f88ea90b961f6a0c4c49501060544751823d2526040471685f11d520a1c0c4920f007e04520a8c1511d3e08f415581011c5a44cc748803f043e4a0c34486f10c2244c40e3883283ab0a040ea415182a212c441942659d360c5c94342498082099211ece97047331f463d8792840b165c0fdc797250507a620d8e9d084a3a940808e2d096a114a0eac2530571074e0058156839345443b38406838f3aa42568ea109663a9c1e980830386019c951848b001607ec0e581d31d223a541408253031247e48aa8ca10dc6454411c8407081217340e385190a2e146c4a18e8d06f64a220c4d24d02f706bc0d8928a82a307548984117884a12bc08b81770a6a316a095d2a305460a741528e9b1d2a3aa40d680812559045e9518035079a0f541ee8e9d1d42123465681f91d2a41347544115a2663a42082c03f01b601dc10f810381ea3a5a07cc2830016469c8c7820918b603ce186815481734a4c26040b5850e4a4c05a8e9324e639e205ace0f0652316a03ac3d3093243cc20485c11d2647dc28780670db6020c00580751d2a172c05a8e97052e44c40e1823d06f20dfc8528e8e816b002c9498699035a075a03ac3d3093243cc9538408801703cc74f800b0023126c24785828017002c007cea90bda3bea005c10501f2002c7538025022a3a5c08180751d1a02d4749800f017203cc74f85c100223a6c0158101253a0f1c71684ab1f16103410a8ea10e623a442e18263255e179a082c0f900163a9c0798e9f016a3a4c00780b9020904560798e9f016a3a4c0058ea701f200940158101211a38b48438ea281f3040c05a8e9301e63a7c03a8e8d017203e408a8ea90b82004474d8299053e3a5c74a927320a6365475186d50e66323c0f48ea1204a3a7207cc0d7020602d4749800b1d4e03cc74f80751d1a03ec05992a325263a8c74b80f905360a540a88ea91d2a1aac2e092a4822b040c05a8e9300ea3a3405c80fb054e0a8474d8e95035a0c5c667410380163a9c0798e9f00ea3a3428785151d4a040c951800f1d46035c2cf410381e63a7c03a8e8d0a2a3a9428780b51d26002c75380250056040c0d68e9b0202168408c8e2d1d5204548468ea3210e3a5c94e83c71a79045606b8c9e820701d4746814f01e63a7c03a8e8d0a2a3a94287800b1d4e040c08c8ea88207040c05a8e9301e63a7c03a8e8d00c602e42e083a300163a9c012802b01063a842558ae101b1) (q (ReplayFast.packedGroup 6 0x12ec8b6809a8a2719844dd43658ac211521a7c34f0a36144c806434fa01e1454808434b86962bbc4b3836515810d2e1a789c106962dca1a7c353069e260a195c84f06563ae42368f6e8ecf176c080473f8a92154c4d1473789261302398c4d71e35137626e85fc88bb12b422e472f81123942384c07f0e111ca65508579151d1c967908c18873f0e7c326471f8b0e256c38ac1e303ca277a387c70f0a96155c56e470f959a154456946ff89263fc2371c05723151b7e040828122a9104e30e862900de104a280c3ed0a0245d236ecde5028a115a36dc5110a263d8a36cc4851bb6120236bc4ed02751b5621d84888da7199433488a08d9b38f40b28f0e8d9342ec1db46c7a036240c0908a8a8d8b2994472812916391b0e274844e8d7319bc84c46b3a4e2048c0908a88822b0b5408a428f814a04ea145c28f05163f22355c9cf0cc626e2342ccf705ed19ee30e86150c4618a494b46338c7218cc56f46778cc62fea32ecbb51825116e31d845a83130b9c0c443b18ac20ec20bac46702e9195e2478768816f43e405b46118bae49522fdc2c92465179e01d92508bcb17648964225834608922e6c19d04711726274925c8b87021493643e38c8e0f8a2d9c2e720d9167e2ec8b0c8b1718f443a458785da45ea2c2cd931d91160e317880c8afb18cc58b45778bae3ea228fc0eb1b8d146602d90928a2f0a844f845078c36381a278c1b10cba45e2277c2a30419125e2d58549092d13162ec87ca898716ac2d985068637190c18d44bf839a493a24bc49720c912d616b831c8953176c3e5414d8bb6206a0a4c14d029243aa251c5ab2399102e205844e89431c043a5449987da432c24bccd70ea112561f684e1024620a2230c6ff02a9116e2d785df0b89114e5ac812911dd103e26b8562881b155c5d94319863222fc757440ba056169a1e9c53f020e0dc21e6c1fd029e0c7a1e0c5ab22e90efe16b921e874f123c25e438f83ce1dcc37b838f0b710e961f4811b0cad0e8e0f881f50bb247ea1c9c52524790e0625992b486fb048409388e686f7428c2da906f003e04ea1b6c2d509b10cc63c187d102a631c2195c84f1ed50c6604688bf1e8a09647ab4317803e00c409e4315819606ea189c30118950ae6469812302422a12057c0eb015d0a7e22d843f0942117214ed283091e35ea14dc05b00ae0692146c37d23ed09d61f691c684cb0434277416d863605b48e6423d8ba21c3c1c042398212062a112c0eb0403015405541ff83ca35e20f4c6671735075e1148b3b1669074e5da8c24838f183430b901c838b04143264189a2162cec1d5810f030f32b419f417b963e1b5a0b3cfc30611057e36e921482a30b6c1818ae703da054c01b412b83ca26ca08bc35f136504560f2822e820b18cc31a8c0c8207176c13e40f99bae03e42ab8559175903e66eb80f917cd0406267848881f3375c2aa8bb081e72f642bb8bfe8017453400580f31e1a05ac72340f382ca058471d40cf85920f2a064c2d503ce499c1198e3f032a0bda061c3fb08a902e61199258816b1524865407582e627d2036c44d00230fa42de400f8aa21932006c1ed02720c22005c15f02ce05bc6f84007892206c434c4005854e0362000c001001e03d43698e968003000413a84911d4e004474f8007020238b40c38e00800300147498001000e3a3400780cb020238b40b18e99064a44541e283b315da0db2002c0071d1a001474881c500da002c341910103fe0c4c74c8001001e036c0808e2d00c2033c34c83c50019002e0028e91020238b401f806d001e036c03b400580da003c06481011c5a002c62980750d06052c74e80050daa463c39980b50102020c74a92791d4102d60808e2d001e001c629814b1d3a316c06d806122aa030c20c8e9f0e524a0a002c06d001e001c74681011c5a314c03a8683000a00040b18e99078a07fc1868374800b04047168005250501d600081011c5a001c74681631d320f14036800f01b6018463e8c7b2202003434c80cf034e07fc2618e8f03863a5423082690ca90036040807f001a3a547478dc103fd01b600781011c5a08640814001801e040c00780db020238b403080071d1a3a6c0d6806d22aa463c34c868300023a4c18b8208800300040038e8d1d3606b40808e2d00c2003c06d806d0d321a0c0658e2b00ea3a42036c0011d36001c746800f0196032400580810106003474a8ea100da3a440e68ee91d3a02e405a8683220203cc7158e9281e70c5c0ff40b9801e032c0808e2d0432083c74940b5801e0404716814b18a501b600080071d1a3a6c0808e2d043e01b474983170f9901b68f580019d3600040368e9280eb15f4007406d80da0204701406d800e3a340d6800f01b6032c0808e2d00c21a643418275047201b474b8e9d022a052a036c0071d1a06b40808e2d00c2003c06d86990d060324063800b18fa31ec11c8e9702c63a64190832b00da15f4748406d839630ea000c30d000e3a3474d81ad001e036c0808e2d18b6314c07a8e97043201b474e84191d3e01d4000800d0f424aaa036c0410296483c341800d220207fa003c00f01ea074c0038e9f0a6a3a9c2948ea5020238b474b806d1d26003c06d80f90e8a089475180158922165c26040079d2e01b47498283020238b410c81d30a1e001c34190f3220202e405a8201002a102a05cc1d30a1e) (ReplayFast.packedGroup 6 0x25542a98950951f154c2a48a8e9c0318dc31c8ad8851f0fec2ed8707018613ac276828f090d2a5e3278a969be30a0c3744cb987f61222623c3ff00b61152392cfab0e492f065e08553197124762d7891c97c702542bac179188d106629e84190a8511d6890847481e703cc2ba8be29bdb04dc8ad4de58aae2f1a6efc5571799376e5e68553183d372e2178a8d85ba2a326e3c1370da60c146e0c3ff07ee221a4a5c36106aa252a4aec95d141536f631482e106e12bae575855315a92b5e181830b0266221a3eec7dd110e0c12563cad713120d4c56344f1893e13c257ecafd01722d2a6d6c303060a1b4479a48bf85be22fa6d2c6050b7536561f68b4e9b2719a43308ac69b23199c60d4d259a4a09da6c5c0eb04f12dc616b823320f92c065018b7101722c026c4c13f000135ee330866715d535e63308d698cce26ea6b2c66112d535663348667140126563478ef8821b04347d1473f8e7e26526a8c6691e2e405a69ecca100112f065e0854d17653496881827889ab135426380d89a430ddc19d4d1da0de3472424c64f1091346e3348f6c9a1f19845bd435b87ee0d6a685c36906ce260a67bc035004207ca66bc661199f199c60f47258e4a2ff2654c61f066923be4918a45012a2e7a3e1c3690f85003600688ee9943364405b4bbd8996136c06c447588ea2ef24cac9950a9a265a647c01f03da0c2402a859e9917105c13d4c7d860a2d8c7a34c7ba47a22f2638c6610cd22622634c6611311319616d832702ae041c1824bff82722ffa56fc27715be09e262dd25b08ad10362a8840c98a715442ac8be898a306e406c4c4384663fba61dc36b2451294e52991ec97ff04c401b4bd9a47a0cfa5d6c66112452d8e083833a8b6716cc7fa468589c204a43424b17888a046c0cb4753a33e1d4a205c4e908151b0e2ad86c2881711142ad840a9607078c40b48c5826e231422b4ae785ae15be119856e95bf015c0fa4acd83b20932560d03f067d03262d680c90b7105fe0bc84e702fd174e1698d708adf112427381790ba615ba54bc4c502852a3645d86b494e7154431b8121231905fe0bf8d0894c30c640b28c5094b305e47924a5382f2468a4d7c7710bd247824d6c23313cd25c6226858509da13ac0f681eb006d25b622b84ed1285259e16a91d092af255c4b3846908ce3bc24b3cfff08da3bca4abcef5200a11ac8004943a14a0692477c1eb10a5239e0f3836c91a742a438648c5826e18a48dd48bf862e0c2245dc18b04721b44576472f8bba473200cc0190e5d146600c851882cf00640b3415180320542132c01904c90cc600c8330914300647744005803200120dac0190369225600c922085830064160489180322c0a446c01914e50d6e00c835a910f00647e14881803225b2175c01905d521f600c912290f3006494e48758032310a433c0191a15218600c8a6090bf00644b8485d8032296242cc01921191d6e00c875a859b006416640d980320362264c019099100de00c803690a7006480c484f8efe4732424c3e103010d6671083591b5921162ed8cbc84b7096c6fc4839864e056a41ac5ad077d20be8348ed68d0b1a147dd4827814e216c0d28441217920768208cea8e4308cc390481784b6332a406c5db014e09ea12dc25b0ef5066604a8198900f02c42218055089920060ee811b15d90fe61fc844e8fef08940d1813b027e043438347e3871243823e3c3c70f8d1f7600c813320151f0e4e0836112ad19f683581568cf30f3c1f845b18236486a2c2c8270611116e09b88271465104e09b88391465034e1088c4c80df175c65e406990720c22013c55702461402012c1231e11006600c806f1141006603485b10682116c06980250032009c330866310f20d441ae841310021e7c90d81f3036e17643e5813c88b71f8c33087dc882721f440b417184663e32037c0690cc20da43f1406b812a0982034c06b0cce21e426b84130cc216c4037806910be18dc40681b702e2158421f8891110e0fa432690211afd05c603586610f86104c406885f0b62009400c8859027a1a4c09187550cf219f40b88197029e05cc40e910b243620d46b28806882701ac33388790cc201bc034855f09ae10fc448888707d218d46bf87790bea19bc3d4864d0cce21e42af86610b62155c42c8dbd0ed6161408d8849036e17643e18f390fed035634f86be80d701ac06a85611b1103566c480d510a601ac0698019004e157c42e87dd11020fb442285d70b0a32f440081f5024e35940f28caf105d0356429806b0a8a22346c4855f10ba41943a885f51afe2202035cd89111a034c037806b00d2035442e8d8b0826228426b8881087e1f741f48d7f0ee2178c427880f102e07f422d8894909f135c93780d30eca294a06ac0d50a1e135c2c991571c72294a41fc54b20c920e631484568d07440434192aa9053123c20348278c521132406c55110bd1f6e09b8454869f0d3c7b44103814e040a369c137089a18a418245b18da616c23e6c2171cb11ed62ec8cbc8f2f135c2fe449787da125a2d8c797107d130e2d884c28f43087c736479b869e3d9a3cbc661107103263b8877b233e1a1c34780c88f27139c77f479180be209a349c1231cc5166633085988b37166c34947898b963fca394ca8d0e522a5a12dc68704b51e0e255902c8eef0e2c85246338c6e18ca28ac48d08d2)))) (q (q (ReplayFast.packedGroup 6 0x443c5c5c66103d103ce0798c0d0ae62fd232ec0f3183d074e5da81d30cba15cc5fd4a818aa215645c54a6b8cc2314a2a1c53d084a150a3b6c3030616485474c855d0ed91f7656b81eb03da1f72188c6510012498454042239af21aaa049c0c501260c441118a6a87bf0bfc1ef4c7ba0b60dc40199166983716241664b8d812a11248a545138a2626e25b4d215085e0eea5afc66315d12d561aa836912c1083e538820e969f3ec400490f9216a440a5a4c21505212c168db82b4940b28145034a6994d2022c1eb816e960348f419a4a079aca25a203dc6bd00f5231e8568ca50795221e51a89e913ee28f45158a59118d1e8635e817c82df221c503416382c63f740b28f5282c705bc0b18f548f1320e463d46d3929a264210dc21b1aea398410c8fac84373f3c3d08f98842f3e4476f82571f910316062821704321b4a062c0c51fca1e247fb40c58436031255fcf33151f2a3c10b821b1cf52a3e73682231f9d2a062448c9a8fd31fa485883ca94fb00cc010813c94e3032c0de4a6f8446088410d8f8e8f771eec66540c5818a39f42e58e7081273f1c0498fcc94db39d474585cb1d0d29ae5828e6a94d3017402f830a94cf2fbc6028579185d281e5ff8304940b053c4d34a03829e2bba500cbb1029e2b4a4fec14f15d1274e1198a1e9307035c1dd498186060c1402d903292ff3a34185494d8cc2264a475cec122091cf639e84588e6311542278f191bd21cc2474c55117e1232e2a88b8c918b1dcc3c287ff2352173a22cc4d308b10816248820490531dcc3a685b70c0a13fa2a4c549105d209e5958c1a8ff7423c6e2811b104d09ee044808504f51e462d785df23991b4e73f8e830b9639ca2a6ca8f14fa153454043b5a47210fa0b3c1eb02cd0c560ee822e85d30ba4121823907210a3e1b28e2903d601a205ad0911b260ed433480b50aa20d5414785450cc2422c36988c5062a3b0442f8b5d0d861dac7d887111aa22d3c22483751de51b4e330907914da346a1dac69b01690a3e3348355051e18bc1da86610f6a15948718375202e1c4458481791a2113de27b87fe851f02d414786690aae29a44bf926316a90a3e31680b5076a151414785d90aca0c547608c9b0766281a1dac0b50a8a0ed4462869b8aae3dd21dac669016a155c7ba86d30d360ec431683e11e320ed48d580088d3702d42ac869b13011b4e05a85570b3e3dd234dca6f24c62da22cfc64f098902d633480b5232114260f2916e816b02d46c9434b85e2180c3264231910e0c0a116ce19245e17f20ccc2d7079902d631c8375016a08b41a5864d0f4a1c2c2848231033219a42cf41998c7219343d2869b05ba10bc55890610d6a046c0b9866911d6280c0cc8b488d2708646f8467ba162109c76245098cd218e4116834b0c9a1e943a6870b016a0dd411885090b3f2c045ba450986fa2d54558811b211e2d7a1bece77026e1e443694231816a08b41a583750bb232f44c1843d073108b6334822d016a18e41ba83550c9a1e943b9878519961ffc0ee83e9085e199c118850906fa184422089e70cc22572284c63906aa19343d287731996199c11887ff09d70fa4272c6c309d508c650081e3130108b605a822d0c720dd41aa864d0f4a1dcc66581dd1efa0c0c217862305be167c02a8231108a02aa118c5d901960b2c33d8276845b19a405a863906ea0d54326822d0f4a1dcc38587851996077473b823106fb0df40f189fd105e27ea1bec97f105e25f2118c7ff07d206042328a04845b18e42ec864d0f4a1dcc66581dd1fa2077e3118cbc816b19a431c8abd0c9a1e943c2874d0dee1dcc1ba80b51d2e27b466587ff0d26012c287822d027e0df44a688cb0ff629a40ef812307d613f479884e5086e10942848f2f1e5a1cac414422d8c7219343d287730dee08c42ec8e9d04591a4e31c8abd0c9a1e9437b80b511d21d344e9869306fb0df43e7469391961a4c53449d38c722af432687a50ee61ffc1f485ad20f21bdc16991d2816b18e455e864d0f4a1dcc37b8231016a0dd455e86390c9a1e943b986f7046208b42af8983957e373c1f042318462260c501847714e108c666582311e2a078c4e940b58c722af432687a50f0a1d3437b8773045a346c2ec85ad19961ffc0ee83e903ee3a8c05a81e50f9e049c4bf422d8cce3d64116898103ca450205aca6b14ce02d45344ea38f9618846894ea182420be274fc2330bbe478274ec7cb0ab6373a6dec3cf0539347668e813c95fb18746de4a0595fa175c26884810882173c4f3895d0bbe281257ecafd169d3a6e3308b4e9d3318746de8411110d3a5e53887d311d513ae2b08d1306ca13ac398879d1e3123a653587d311d13a562eb91588e6f039c39b4e938b3244326e3c7c91b8d0436281810c8fa70d1c3e94e9189a64862047c65104fa023c13d404d803a438c327804d009e250a0a4c06302911cb6033872c82db190c0b643e380660f8a0ffc35f03fd39e616d8f46840b039410246ff850e1bfa104c2830411216e140927c85230a4473c41f7901a07dc42d4e8f8cc23542746c05d0ed93966918917d02b1394602e84009c8f38a46894e3d8cc2103257ecafd13f538ee3e48e2d88b63704519406d83ba0c040364e2b873a12d2714c3ff07ee2ffc4298e30904f0fa44134e21a11e2f5a38cc5590e31381e16b92649c0715840db88c492ab) (q (ReplayFast.packedGroup 6 0x335450940258cc22f1c61489c317e2248c0128af0863f05fc31482df1c8e0b840ac818f0cc2199c7498d7b21b235e459a8c03147e2fa40bc850282ff05fc38c83cd003a00c41848107207202c433b862f0c92082c18f84271a3a0acc15a81e3123d0f3638c83090606046c1a0863305220f343048661081a147218ccbcd178e0c644cf47198f8205fa2accbb11c562b4a280c92f175229446f485010ab119de55c88e3166e2c8c4fb8b1312f2053c0f18559812a3ab22a7cb45125e304c6f4850102f23cea281c1e3029e3cea280cc2f1f262942213c9a7133a25e42a5890e879b1984319840d0c9a1e943a684fd163a2f1c5e8883515a90a464278661110e10344cf89c30a02264a0ccc665139d05fe14883030682066446085590e3205fc2a7867683330f343198199114d0a461848fa10c9218bc148813d14fa013c739845f1a790c6666a8a2085233f44181834102b20c247d0811b031e192431785611aca46e401a81c31e32135c39885710f3a46ac1e283c90b260fa428180090966483431581d90b520a442b783191cf623842db84270ee229444f48a49149a1ecc1ce898f8bbe197a148c6330521263609b8a330da2429448b498b97de301461587fd173925ce38987ea92df08cc499402f805a00bc2da49658c5e1cd24afc4d1087d251620b84350da924fe058801d031d0c3e20b830f04f124f61b3895e918323044d3854f137124e645a8991012a251a49acb9d180a11246154933935e332a492c2dd11763ee248fca4903fa27a248ec2dd11760e423f5d0470fd5245e14d8e4a921f25a44c889c1134e26744e582d707da3a2a484c7c9026e25c41ff83f702cf059c01b445b826e24144a181b3015a076c22d4907932e155c4da445b80ae116a482c6d10f81229e46088af0f4a1d7c3c288a7128a250449c893f089224f480a893e91f70254224914e91e32cac59384a28b8f190c0fe85c719a923865898b3d12f22ae44718b2d16822cdc4fb8095089207f40f18ee1228a3e5a465ce5111fa0c22411c82317611b3e5e2892115de1b3c5f748c395ba024446d48af8e7e1932443c5ad0b5e26f2427c99b137e263c4e2849713491e8e1058e0f16ed1d5e2d691e5109d19168678bc4863f15bc5e289c11242309c5f78aef03fa0b5c048835114061d2c380831e8adf15bc56e864115e515be321864517e50c664a38a050631066632687a50f461d7c3808199115d147632687a50f461dcc3a6856f0eae147450a850b0b5a291a3abc1e319aa332c4928c091cae2f222b7c7570ade286a3abce210eae138c2858e57123a247a3abc123121d15be5db8b8311f62ebc58c856f17851cfe333896483331cfc3338a3b144a27940cc89f28e7f19343d2877303c633546658d908e33230c6028b3702f224821e6c8871cf61cfc0f183cc8ab31d5c38c81e30ab2154451248c18ab215444d148af8cce245a453d19d0cce26dc4c689731a1226aa413ca710419208e1f68b8e8a3b28344178a16884f086c530822903c621dc3b887790ef6420c337868704be109c28e882711e9147684c8e7c884f244c04a8b9285230a44213851d0f4a19344118551118228a451189ef213203543ff48238aa2289a28ec7730ebe14743ff91c48a3b29045078a2f0ffa289a213c21b084e078c43b87710ef21dec2f4866f0d0e29842a8822904be1474411890911e234244704823812a4264585451d971202544824427919629842a8842715b22fb45f58bd7120e07f422480951dc1086e10d84271db10a46148893d114e24cc49f89350aa21472148c2910aa2268445789a513162f8c4b742919db2109c1488e3701be09646ba8f991e9a3dfc7de88228e7f29644a345478e7e26e44d3854713392a0633389b5936a2634417899694b326c44e588b5134e25a44bc8ae71321209e489892b0ffa242a012c1fd029e00920bfc17f14791d5e38c86670eae332c3b885e9150215445128b211a122f523abc55117c90f3641388871cf605fc74b8a5923e21c043ab8ae318162cb45ee82d70c860f323abc5e90eae2cc46848ac923362e3a598cab923362c8a52ccb4117ee2bdc4958a59181d05fe5f38b331802308448c817f1731209e319864d0f4a199c3b9875f122e332c4134917972e2f8460a8bfd1662339c48b4e979362269c4b488b514b225e2673c17919cd3a3685291a09d17191490549fd93fa2f9a739ca7d062e39ca237c46f09fd2dc68cf8b709d0f0fb441f4e839ce2169a73ec095162539ee5ce8c2b166e24845778c0514862b9c5f74e77862e08e273aca1f170a02544804a0394062fba461cc17180a2fbc7db8aee84cb00dc13281070a790a467fe8e7b1ff63f3c46182909c6f3c147778e371e063bf48438ee2815302a40768bfe950f16a45434e738b6a40ba580cb01071938867318e209aa304c409c862f006e1c4c6a84e7195c206ea2e2c5ab0b890ed61da84809cdb18e44174bff9a6a137255bc4b30b4d0fe627483f917fe2ada11cc2391f7139ae2eb84d1197139861f6904922e912d659b8aef096a2fba70cc3f717fd37c625985929bd32fec0a78afa9aeb3a148098fe3052240326b2c13910a5354609c88948a3b05e428e43b981ae0ee24e9cb270b7119765e789d3163503ce079865c98a72de43328c34953b2a7413b485390a6391a606d1af180d2fd6813843e976b) (ReplayFast.packedGroup 6 0x368218cc1b7079a0c645c388f70807155c24a43198b0e100c23786fb0bea16f418c83ed133d11be36382f8863321dc1f683188807288446483ed025236721e6c95b1516277c53d83ed10ee1de4339855707da13ec41743439d2606dc1a14375978e379423b4343804e19844778923148a485455289c303c204847bb819a8573379424a42a393d6284c51082618aae39b2034c3ed0b79009e0348d7900d2009c330826100f638b40128aed1f4216644768ccf03c6199c6bd8f13104e125c5cd42618b3201c63338d7b16a6027460f4069804e198403889c3139225ac3f3809d12b6380c034409d8b0e174a038c027013a19840138373036e0a8c38a80710a8a02bc76882b909ae1b747d98f7b04c20c7c1a1811b03fe36842d5846d17450d0e78e8e31032a137c46e8d6d12510c7e46c809514f50986464819504c10ae6316881b0bf20f2c2778ce3086a1cc2151caa5148a248c477812103c23c747d08ed084c3292c4ef85ab03fd0276701807b00d315840348025085e17340b440718ac23ed2013caf5004e198403889071386267c4c98553105d01c60138a83004e198457a82611d25009e57a80270cc2270c4cf83751325009e0db80270cc2027445f84d70416377c6f285450aae240c5c3807115a9098632687a50ee609841e68ba2804f027403d8661036e2bd432687a50ee60c643a6802515da046c84784fd0c0a245460380271729027604e82a3013a2bd4540809d0cc2199c6bd8b53080628fa151c6190b320a8c4aa86611bb6161c59542a38cc2376c38a8b2a813b06dc04e837306860ae42af831f0546157c09f843d0bf20e640ad865518b2213465f42a3887a338c10682a307950d0e1b986611bca377c38f813f1f5e2cac78e877b09f21a3c4818ad50fa62a2a15cc13f06e62bd43268fb51e621e9442382b90e361dcc0f38cd506850c7e330831f138503f6166888d0795027607e809d00f615b40db80f90ced027604e83e908dd027607e837315ea06dc71e809c81fb03f403d856d036e2a0c33bc3e915ea19343d28e930ee62bfc6bf85bd1332078c50e456d804a0b745768a7d119503f61f480fd08df15b433b40fd81fa135c2af81b707d211bc3308af506e602741f48ddf1afe1dec347869d0b0e45bc2218aca8d3b297446c895b00e229ea07ec0fd041511be3308af1180e248c5e3846f154919de57a864d0f4a1dcc37b85991afe2bfc5678a85230a287204ec09d1f460fa432687a50ee610c479888471afe0ae22b6c56d0c331dec347866115d629d45a991851d2515b62b685530cc20c622b6c59b0b7a15b22e3c2e317b20e3228ac0e10a29080602a82008aeb198486945598c8e2c022a7c64f05c60eac82a85410c32203a2a0c2e307562cec2318b0088ef049c23b451d8756431a281c093149d12d60bc88b6894f05cc70344a182e646820bfc17f04bd125e04a81fd1d9d125609484778fea40f4326446f89c604a4908922c880718e43d5847686cf0d4c52a436186d2252a1a1c66112b50c761b08342849f129c55b4201953a0804065824e84bb32b48ca40d586ce0da44c440258cc20a440128661063a035412e840314262b2c5c386390aae19343d2877319aa2e8a201c31d04ba1984221863908060dd4795444391ba2b54205c0270aae17fc41744038abe22fc33084d70c72082c1308ddf00e2155c48140718b5601c40138a2080e307f42d581e3012a171c70a8ecf080601c4221843e84c320bc3269021063109763308af112462f1c10dc6391bca19343d2874d1cae301a06ac02504c20c7433086670f820974237840b043603546bd446f973e23dc5d18b1514262e6c66a84450ef22e5408d86b88437098433087c1063a199c20580d521b228fc60f8827012a078c0fe80af1d9d03562ae87c1088a46e436180af02aa046c1f483c908de086c52588c9146e35fc06a90988437078c43b821b0ee21dec53085e90d0e08a412f8095122a3424496446f91ca27e45978b8d1685102e74988ef1672248c205818f015e301c8d5857518590c7633086671376270c4c9896b0c720c744cf83758aae20ba18ec8b71326252404a897b0f82102c0c780af136646ac2ba89cc84c319a43308d1b18e23a3c5638a0b03c602bc1ba8ed084bb0c2c09c876c82ff087412e402582fe0b4416f82e1004a125c28e815904c20d04185897f1f42140c18e835115ba236c4f48ac9092a2b4a18ec8b5132226744a38a0507da025475b42618cee15040ac84a104c20c744f489691592153c0f183ed23810c7618e890b1456269c41181e302464704237431d863a1d2c0488e8711e90c76380831c84c324045c28a1f133a28042ac81e3012a1c0c7a48ead0d3a494c8d282611e86086472044a1978a2fbc49084b5094202422a0cca30cb60e743678add15922b4c38784e107da15042d58af28cef2ae459b8b1b164627dc589897903c60fb40ac8677029e110c7a5454f91862b4a28ec497004a05fc17082df0c52391c0ac86631d2644d410789fd15d226e40f18b511e85140e5778351138114065c28095143d125e012817f05c20564280893f0a9d0c7e4e4899f1326125c4d4402582fe0c7c01284278cc20a461b4835512d5009616f820b05c205641688025023618cc330840d0a3a0a42012c633004a1984206864d0f4a1dcc3a68319105e23dc0488b90879b))) (q (ReplayFast.packedGroup 6 0x102c1b3809d0cc22b54931899e88170d9c04e86610816110c46e440b8cc2114c20543678cc22a2c3308eed0aae0d9c54d446f8bba2312229c2d30c7216b491684950df61bd42fa84f70a150d0e2ed82c909a20d0a221d263116d100e169926323a2252204ec66101fa02742ed8403125a3e943168b43074319541d081791821100e7c3866117a2100c496409d9f0e198404e440b88062b521b3ca8b0c9a1e943a686c7211d01c63308070813b2be404e8c32859b407c68942618bb60b242698342844f0fec272417b924a3e9454688be81fb05ec07e8b8a82f703f40bd8b6c841f1f54107417b82f603f439f420f94e2413c5de85eb146105ee1b380fd004a077413081eb0bb20b24330820f1ac22bd43338d7b102a26ec7bc8c1f0b5a332c0fe817b0bea089c7ec87a9060222bc0b58f2884c30d9c07e8025228a198457a8e0f03ba199c6bd90d9137628fc60f80950b562cac0fe817b0bea089c76f87a9060222bc0b5800081fb03f4130845281fb09845aa8261004a077426b80fd1462177433082cd164e11da07ec36704c200940ee807b0cc22b2c47b8639174e332c3b887790bea178c33787a90c9a155c2a88b8717223c642228b170b1206e418082cd172a05e407e8b0e859b2b2c5d184a31325098605a866105220d9c01282610ac2311c16681eb0faa214a166c26106ce1984205863900f600942b08c471bc2008c67b81dd1e321c8c27283e90b7a1dc43bc85f50bd219bc3d4864d123a0a8c22182cd0aa211ba166cad11e3211142c4811b06023144166819b07960a9c04a850288df2fe45168bdf1a122c92221c92d122a232468488e4854725244d989cd1a1225ea130c661081600940ee82a309ae28c42ee8261133e23c45e642a3804a0d9c330840b03ba0a8c1308bd11206332c04a877b0d0e097c1148233123a2c72205c42706ce0094330881f081607ac0f688530885102e0ee8af919961dec34388dd13d6025412f82290466247455d436788160d9c237840b004a077430c82d31ae219845d146198cc22b2a237c40b0cc229ea205c66908162af42058661004a077423786191b2511be765840b8cc20c74330840b004a11bc0f882c90bb21f2c3108b4f0d6e1132237c02503ba11bc56a82d31ae22f32205c6610cce2a84554802503ba16ac59587710bc607c426b82c90bb217f452e872f12b50096012840b1a3508061008b0c8ad315e42b4469d8cc20352205c6610816009406a46058d862a1c407460387da13fa205c40b004a114e3348e9a88170094229862f0816181484887ff0ef61a1c30185651d1e452c22487108c07009463890170cc219a430182db16121a743da83090e2246e40bc92428d3b19843348e8f12ba282c2f2c1e304bd102e012901708163dd2229c5e5004a1984229862d210a19a480b8565141618140908da08c0b2db41f485610ced114e3308025210a19a47ba845307da26240f28d9c8bcb19a401285e50cc229dc0f2866116120b5430246778e622db230cc2d30c0b35c45bd4603804a02d22f2c02518d10d9e1b3835f069225822e9c667154100960128027242a44ea2e6c58918a10d9e1b3894e8a1319844744025804a009c1a085e5044a0c2c1b04025804e0d041b0807b085e00921acc12706b10dd61a2850885330b6c57e404fa1d20a62026c21906e9008681b91b1082e014400f808f0c46013c184862100a61134658871b0c9e09346948d3900421944243845f1a823214235804d1a0e0654479823311bd166645d90e089e30a4c278458798ca056a14cc2990f8d15b602a87f686eb123c706431f8cc21b1a120c5631b99009e0ef8661063e009c1208599152e0dd46b44241863e19840ef824103d335a40f481e51e5620541f684fb824e3c1a120c31f0b31009e18f866103be009c6b482410b320dd60f2831989f60b541178814848317ec2f2824106310c7e0db8661004e0dd42cf831f12f622dc2ec85e50f9621c4921817913650c7e013831f06eb0dd433081df0ada264c45b899f139a04a48978275132a1dea2b6c56d11ee2e1c5d381290b5a07fa2b6c1e505da11bc5e885ad0d8e07fa237c2ed07da16f43bd868f08dd0dd633081df004e270c0db8375063f18b42b2831e89f7199c59a449798de36bc10f8d468633413c42f41df8632077c013431996a606dc18c43439462177448843198cc229ec46c8aa512b6009c2058a8b06320c7e2ec82c90bf617943e58f3d10e22c141774319954a2364205859f1515077e2f281df044a0c220efc5d903bd075e3178564804f009c90a83430cc20c6418f858703ae284c1c787a50cce2e6c23b877b0d1e0bc417c86030236193422285511721075e3308343063e009c90a8319092e23b433381d7152e2cd44b38c2283af0c7c1a180270cc2161c24b88ed0cce246c04a84fb0ef61a1c3478e3f23b6075a27dc6670b0e2cac60f4497836e009c90a83430cc20c6418f8587092e0e3c3d284fb0ef61a3c8ed82f105f2180c08d864d0a8a115c225910b0242239227dc5bd0b720fa42ff864d0a8a1cc224bc5871192125c3bd868f1d41125e5958a4a863f009c90a8b53036e009c90a83430cc2256c38a89df063e0f343bd868704be08a459d8a6504663e1a1e6cb2b15510c661e6858706322e1c23b877b0d1e049c17c447796562e8a18cc3cd063223b479583ed024e) (q (ReplayFast.packedGroup 6 0x7a43b28199062e16ce2fc85ed1e32139491a80928a9f032416d834106090cc60e58330833306644c34487825a03241518341090e06dc1a080c905b60ff61fe8dac890f0b6c90a88c7243632a42c3833b0c62141c1d784c907560e5408d81dd2372057c914856110a638e46898707039a15c41c083e9246a439c2de87710ef21ecc3378487012624ac5a09099181d121e4e789c7131e272a19ac36316990c5e1b18b7c83a30d8c5bc412d96da03241a09215118e04b40b7c64724360b6c317833702de07442ec81a321fa19520e8c2db0c8e0cdc1d78bbd06764854568921b02be07cc67b81d1062e20ac22f83350346328219ac2db0c5e160c7a78531087d0c5e5de85d72046068c24284870862459a0b7c2db0c8e0cec19b921515a2486c0af89810aba13a43b5816f041e25947d08035066904b61a080c9242a2b4490d82a3062e48a4096856301f2055c2c681d323ce3a2218bd2150a9e0b242ec81eb062e29c4827885f04f22ef49278a308a9f485490d82db19ee36b48838e6b21b244d48878095102a3b742c681d308be1124780451d815a02da064c2a301921f841ae880489ef41d40cd42c1925604a45e7417f979604a449340c98a3a032456282a3068205fc16485d9019e06dc0dc88d7058213345188f8709ee1774259808d12221b0478c86b3033505fe28e80c9158a0d040bf850b158a06dc1518a6313ba235c3598959154e33543bc866f21322a620bfc51d158a0d042a781b70546032446b851d13ba25647c38aab0b5a34543b8877b0bd21a1c2ea817f0882023404a8a790bae134c74a86d88a3b2d4c064c51d158a0a8c1a080c90592176406781b703720ebc06c84cd1462177425984f7011a3c64359835d116a272c48886c10335032628e835d06820a8c0648ac48a83206c4bc40c9819206dc45a40c9928e142c064451d85460d7435540c9939603244bc431785c62cec1d58cad16010c1e46a826684430b6c1109095043a07ac3cf422185b60c5c11083070da214367fa90ad02ae0ce218bc2db0f3e4254099812d00463fd2110c317043b087472d8b631fe9087630f83388427084c53787cd1ca9084e10e821304423992285d09f0c8e1502281cb53024e3caa173c2e722bd13de13c827d039a1472166c55d059a04d609a83ff089911de31286290b65116e90486028193079c0644453a4d62d6a221ca9f1dd62a22206cba907da2f4a202c1d91539100e78f8c348547192c1514335a2ce3282151c69d081a44ec16d84030682110c206869d080644ec90a815f03e607446f08b3b246e07741a08ad124360b6c2b08405101e3f1430f861b066a113c38383e90b7a0f1c3b88a8f0bd219841518992888706dc6d6426f8bb609bc012440d8682100c89d869d081a06dc3cf81eb03da1f544298150881b44ec1a084030d3a0ff63cf81eb03da425431788c70bb20b243ea80cf09ae0ff42fe885324ae0eac1d7924f230e07bc13c43f98bb21e7c0f590950c5e156c36187cb07f2089453485650012204487c440b8c8e1e7c0f582db0c5e176426b8331066e206c36443fd85b604b40f48ff4866307e465285fc858303641609222860702941fe876682a3191c16d830303d6425453e898102a242b419d416f8aba13a416d830300b605bc70c83310822414481b8bf4880719848a443a1a18e3cf419b4367987a32cc0c28cb686b70eac71142cd86b6225214dc7070dae030a130c005016900868458005884e02740db80050c5e0274010854504c204dc54b8e3b03be115c4b6845b0c421b82130ca830043001404e80211b8e04dc54b8e3b22b618cc45787a50ee6077c0ee82fb026e1f242de83e912e226320efc5d707f636e2010c00505da027401081df03ba198457a88af0f4a1dcc5958cce804313442eb806f204607a40d9826103ba00842028563020a109421886d119ee120482290d484c3188c26883090e0a101421881a3243101c62ab9164800b0d8404e800500e2029c13083c721fa1ee4081901d13a2073414d889a84c301c4117c373019d041621884371b0901c6082807083d3185c83f417b806a415a002c09d02f618b401380fd1c660b2426285651a0606cc3108983000a28c42168437089d05ee082866103d2174a082c1b7013903f60f88026813b1984148809d016902a65bd898919aa282a04ec0fd0cc2027431780a90bb605ec31c88dd0c7218cc3b58ad510362aec08285570eb905ee07e80a90bb619840bd86671af626ec16484d11462177460f8757102905ee07e80a90bb602743178661108a05ec11783fb059908be80f884519de071c267826114621ea469a864d0a8a10348ab824f18f61d6c930861082f724b41d090308153027433080fd015208bc3338f131af628fc4dd817b1a2a46fc59a8b710ee108be40a80a9813a03f431785d70eca02a4748843108b102a631180a900aa015c184409d8cc2027411783670cce35ec93189ba86cf19842e9822f81fa0d9c316809d0cc2100c2ed8655029a110c20582d30c7208bc0ee862d0bb619542d682c904c2477c2fd86fb0a1a1774114904b07d23e32205c62d0bb61954871814d157623742058ae48887438c46c8a651536102e0bc83731a21100e2058367013a198407e8fa5080627ac4b38aba881703f41b3809d0cc2277c2eb8fa509a62994119895b0e2a205c556893286cf) (ReplayFast.packedGroup 6 0x399c0638213021e356c6ae886f247a191c29485311fba14640b58f268b3f03dc7ed80db09bb1d0425d84d588da133620d8fd488e3399c01d80611f9601f407b8fdb0922036c06584690a2a12ec6a2825104aa1d041098fc90e12001c63c8f8307123f4a201c0f51f950f0e0758ede874b03c473343a188363f5a04dc5171f91026604d809904aa064c63f8fc885cf079c3254075834a08a403a423b820612fc3dc422f915a04844a841d191021b920c4c189138d02ee05d8c52831302ec0e8417f9bea195205dc88f04760b9c59e82c90bb202ec0bf8a3123e6307426e84cd111905fe61a8f1f05ce2cf41178c31096608ec2ec82c90be217740c483a1154e193c3e585a7179605fc2a28c0b211e1d444888c26845f4ad405dc23b074202ec11743a18476176431782e710362cf2173c3a505ce2f2c6188c2707421c343db8c3501762bcc1ce863f24b2449c2e5865f0ace302a1d2c2e71796309c618823b059217641d0873b0f0e279c2e782290bba09e4518808d09a22e846f58470874316b405d8af305ae30d431f86cd0d510b9e618823b0592176460582e71742358422484030c5a195400483a921f206dc43842e7a3e6089c60e423b8806062405d8af304762a9c1698c27168e30c4173817f0d450b9e618823b184e292405d8af3154e0b4c1738bf3198a302a173c445074a1b0a11dcc270d9606260db84028177100c0db8189167a02ec5538927019204848f686fd0cde0e840cb40bb817608ec1b581890bb2033c1ad82e6847730d43318c1d0d96309a05dc189167a30c426a8a4901762a9c1e180c9138e08ec2d68c2689ab249c05d8aa70b3e176c0c48b3d01920b242fd827903ba02348ed812109ed0f0e61885dd078629242688a30878730d40c48b3d019208cc1e191db0dea19643a943c383c2271a05dc36b0c5e02ec2cf8c3103122cf406480cf149208cc36b40bb875e167c6188189167a032444785d709aa02ec52482330d9e17f41e18d810daf360c3b246cf9a6a4ad425686d881770e544938189167a03242fd81dd074202ec553862f06d647fc3b2459f83120d6c5538229124e2cf4064812123da1bd48cf89f5074305e4605435b9e7a0b6c90d836b242a07341d090c70c8e32a20c4c0c90756442c59d81890c8e09745538403138e06dc0b989270242065c35f86f90d9e0be212ed21b06d632b4654418996760eac4e38cad06b60dac12e8aa70d9e0dac553910b02e603240c491c9124e090e090912505f1062659d8cad0ab20f2432786470312271c1b58aa70d9e090c2ec859f179649a436b8c4b15a209442b281f5197630f465980390d251b5e13e91b5195e1952367c1e5184d1b2e4938a490d9e1b2c5d046cf924e18bc2eb876520c22514605924302f22cf2365c9c703c6119404a86cb179637ac09187990d9b138c60546cb89ca30c41f485ad229e1124605464382e6363231dc6430c762bea360d10907950d3e1a7879a86bf0d7c52b4353868a0d4c5494349934e0d244a946b98a0a3e8a35bc6b7249515661d582e30ab20d6a35bc6b724922b0c4ee46b79382492452146a3a2c20bda34ec4e70af21eba2e3c39d063508f61ce823c84bb0b8c12e85c68c9733cc8ed4639a46a40942d34211850608446d846338d2a17841d3434d819224f41a646199ff23f8c10c8e848bdb188c18442138426338a2f1c45708aa13b474645d58286092a2e9c05f1bc1156e317881a87370e6c3928bf08a9f2bec283c6630a0d147630a83908a0f06dc57444f383c625a2237c4d30bae11bc2fe44df89be3afc22844df891a119c365437d8dc233dc36881f10e6a0df427944c98dc2245a1cdc72518190d3e36d834e872f0e6c1cb449d96fe1b340b581611c91121e0c58fb888ef127c24e900286c716340e9900886bb186c23b43359fae126c7ef412d88821eea064c0c9025a1f5c1b48884825b0cd409680c906820d7490a88c7090e05ba19ac363066a03240db8e92881706dc07c43fda42a2db21fcc9c30cc2270219ac33506c703241aecd0b13820d8c5b9422184424254098850d0f3d0cd609682db06820cd41fe8341025a485419a88c705b6486c65485870676185c1d784c90a0e2b440af80c910a6158471c8cbd18a207ac0e6824f0e0e02bc1e384af06ba198447788e91c6d0d764e085b318550cd60648e92825b032409641338266264218fccad1cb60e2a18bc31f0d650b9e1e382a39b163492096c7c3025909d632382e6843b315c06c412d825a27020f4d07b211d04ce1ae8a78825b0d7455140c9819204b4016801b06820a8c3cf81f3114a1f5441e412d825a03241a081e9090e0fe4914879f212a04cc08d840b0c8e032416d862f05460d04011833703320c5c10e82750c9e427439c86a323be40dc28e42758e6a1d9426f827506690fe61a080c903d20b6c1fc81511b590fe61a080c9025a07a424383f9025a07a42ad85c909d211141a080c9090e191c16d879f1b9633dc4b2802322ce0cdc8dc87391d763282243c64705b648544638337059f0ebc62b8c5083d3032431782a30682121c0f49229212a088408d86170eca0b3a10ec36316ad07a6243812d0a9e0a8c064811b05b618bc1a081e90f3e07ac10e86170bb21d943e582cf859e066418b833504ea3dd20f4c2a301920b6c31783410f3e36b402d86d12372008c6f08ff50c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x25a06dcf2704ea0c3402981bb077a0f1c2ac8fd308c2063c1728f83032a15ec7e482951aa9022613a850f008e01147ea8edf00a6356c02e843501b602240458fd901da064c0dd813b078e0b6c23040ed9cce0384627869122a2106c8fb8fd681b7399c01d805d0a1e35741ec83db07ae0f542c18fd91fae23e482c408980ba013c0e84047808a3f5476f84351cce00ec023819301123f740b1816b1e4e187c85780db0a1e356c6ae83e307aa3f644668fd681b7011c0228fd5086a399c0448fdd02d63c9c0ce8f8302c6187c85786470a1e017408381931dbe00ec0308fcb00fa356c6ae841b1fae23347ec808b1102036c274852f021a3f7c56b88fd0356119437f83e51fc1036e0458d5b1aba14e428c810f08ca48d2044c04501d9011e76f8053008a3f5421a8e670076356c6ae84311fba058c0b58f27037a06ec30f8107215e0174819859509d204ec32383fb0c72485439a8fd904a21452022cedf08da0fa425b8d5b02160114044804f008d0226063846d01c202240c991290e9102266ad804f1fa6031c733806108da038425e8741018e038403e8d5b1aba17bc7f082930d3206b40d48f53207e3e0a023cfd3010e022404591111f063f24241837f104101160858e671dbe3f2c02287270216399c7e58edf008a469c2f3821f04264544030846d008e01f406d8089003600ac0458fc91fb2046412a83d102ea14541f88fd70aaa026e2128fdc808b11b434887450d6201146da825104aa3e4404d8fe081b73f2c733806108da011c1f4807d1ab635748a891a70bce084c10f81191e4e016c0a581751fae069c857861f0c8e036c2988529208e09941ef8d4c834f10940b141759e4e0f3c24784090cf2195c1f9864109ea143c2d5813d0c3e2c7c0ce8f530efe3e0c0d386ff0b89052e793806101f6041c0848f5302c63e0c0d386ff084a3f5c1e7848f0812195c1f986410986274c2e24119823605ac0ae8fdd1ea6052c32b850f02ae056c84a8e1082173b7c21e84291fba16047eb40c7892612447f088911fbd02660299036812f01f4123924f04a23f8404b829323e9014e0298098814311b490b874880a7014c05086270c3a356c6ae80f11cce031c7ea867d01d710c40b140c781d63e0c06580cd10be3b7c07b8fdb08da01f40788e6700c2031c43c8fcb00a60284313861d1ab6357433e8f5302c6069c37f81191fc103ae0788e6700a6028407585a121bd03ae7ee81cf02c5014e07880531faa03dc7ed8e6701b63f5c07585251fba16041e140eb80a63f5407b8fdb1cce036c7eb80a10c3a18a406680cb0a7e217c76f846d02e9036e291853502c5014e07b8fdb00a6123c1d0405381b6014c7ee85251ea610cc05080cb1cce0574793810b00ba141409e814103660b7416d83b280a7036c050854500a6399c0b1816b065a42bc79340538a8a028430e8629018e014c075853f07aa0bac44090b281d7028430e8629065a044429a837081b7028406680cb018e3f4c0758edf01e221e47338fcb050a080c7ee80db035206b47c18f53039f05ac4378f2705c62b6a06dce67007601f405080db241e084c0e7805f02d607d417f8f2684073f4c06380cd019621e47e5828501d63b7c0788e670076018403e850f0142036c29185251fae3d4c0d686a1241e057439982131e4e47dc0e7810b11423f62050c3c301e2399c0508fdd013203dc7ed82031faa058c0b585811e4e3f5c29a861e8407080c06380cd0132032c43c80f11cce02847ee80f71fb6356c6ae816302d63c9c30f81070a6e14bc3898519021d080e04c80f71fb61194234846d1fb248d47ea40a1884a3f5c04c80a101da05d606680f71fb6036c1d3874522a2327c2878656821f3f2c7c880e9239e0112050c0eb1dbe03dc0878fda8133028404c414b884a3f5a050c0cb019a03dc7ed8fdf10be3b7c2cb8fdd0142043e23680ed88623f52050c0cb019a217c76f80f51f96028406580cd01ee3f6c42f8edf01e2399c24880db22521ac2050c25104b209547c889f11f91026607b8fdb1fbe12440508fd701d63b7c07880f51cce3f2c01d80991fb211a42388515055a351204cc0f11cce00ec07a8fcb013203dc7ed849101b603b425d8d450e86084c8c186b104a2095404d40ed81ee3f6c066846508da34b47ea40999fc2100c03e806701ee3f6c24880db019a356c6ae82ab050e1cdc3a287430e82469c8c18699000e1c2407880e9035e3f4c7c18e6708e23d4c01d8fd9021e0264232846d02aa3f54199902d208e2282074ce6704260cbc7c840a181ee3f6c7ef8491040605d47ec83dd074a3b7c07480ed1cce3f2c143828109aa3f847e4874508ba469c05084790a2e3f54109814a874b3f7c07b8fdb09220e9434a85e109a90e967ef8203074a05d47ec80f71fb6124420183dd050e13547f0874508ba469c23285e7055a1ac20bac0f71fb6124426e87450e86469c393913f2306100c07b8fdb050a0a1c1408fd31f9205d476f84cd08a21d242b381930fc63e0a0bac0e91cce03dc7ed841b1faa0104233814b07a205d41f9821f1265137607b8fdb01b612ec23384cc8407080c1e144d581ee3f6c06d84c0840703dc7ed8fdf0922036c03e82031ea6018c0d7869909b9080e07b8fdb1fbe124406d80cd0196031c07882031cce018401d84711fb20f742cf87091f06172c26a8d448b97) (q (ReplayFast.packedGroup 6 0x17e4062855113510a3e0f8890506d61432145c6610aa22fe2127c4451e321584127859284eb0bcc7c34273882e10d4244427183fa08aa135c4e907a509962ec8598848f017c39a423d99963e1a118c0c906be2b72117c5ab06ea0794679422b8f46007210bcc9b0d5d084e1178123024e22a2108c773105220042de420f8c5e13a48238d508407158414741fb9876380a0f7c0c9217d076e69a903683a3175c39e41cf8bae11620cec2db066e072c0ce41c9807e1a0c10841b398ea2ba20d4ccd5164e1e420d3c4e90599067e1d580cf0a15067616e831e831307942de8cd905e905d6380877081c3038405041638d66027442340e99646053c55c40798ac201e476e40db81b627a203cc5610aba058c73580e900f22a7c20b81d30b1a105403740798aba15840b180e900f230840ba82ed17ce1104612858d0c7a1a7468f818881d301e4220855d0cc603a45fd91ad233503a63318e6b0ac203a40278b5316da2bec037836b082e0e62074c66300f211042b0855d05da2fec2c680e9102a40541158761168a273c37c91db03ca30ba0b1c56102c620520c1c1211231058e2b0855d02c62e640ba818283130b54599418397ce30942b485df017505d62b085ad182d058e2ae866317f6198c335856102c62e042b9866316a6443c3fe87610d3e1a9c8cd8afb242a07746658c2e82c715cc331866b0ac20bb40b18b81221e436422487fd152e1d843b18c2f168a1a9c33689e705aa466c1148d9901d20c542fd41638ae6198c3358b81024215840b1910f14a2025481d87fc82c715842ae862d0bb20b246b0910f0b1a112470b865482bb0324002834c829730ec002411989462c9c6bf4113854a20ca086c0c9139604347c3410f9be24a542fe410d868a2bda085c637073d0426323809a80af015402b8aec81ff1c7c4e18a4503c22a92076c6b71a5d036e2798aee81370ddc19b404f81920d3402783510a9e013c1a880c901b62d7c02783510192026c4f48aef018202ec66a87710bd2036c0768ab91d3e2bda076c34101921e8c32782dd085e2ac48308dad15a2016c3e58de10b662bda04dc0c9069a03041a0809b0bb20b2410784d71462156c360409b809e0d4406d834d0192141a027c04f018218bc2a080db019203b404d89c112d218fc16b86ab136202ec0bc85ab224e1c3434f86a90b6e138c1f484e51339013e06086510f6a2704064896901b603044a389cb0b5a03fc0848979009e177c0c441098682372a07fc0db01db0d3433181b71371036e06d8351139d03ae0ee893281d3032418e8afa81b703241488afa806710bc55886b5021200ca063c6b31b11030606483611c9a03241b08959068e25a2059c561051e04e46b2803503d608c2056c0c9084d026e04d835506a222d204dc0c911b60da4455409989c61fea03ac0a700ea203204bc5af0bbe013a044c52f022501664a981e313ad014e4a389cb12f21adc7ca8958809f08cc16b823c808f1c742f340458c6a18ea021cbcf024624aa019c13f027a016c217402b8a9a110a00ec01d1fb6356c6ae85f6803b010c0198fd7091e00ac0298d5b1aba01142ca81bb009e011c73380b3003a014c02181bb008e02cc06083bd1aba356c015804f04a2195437082711f96084c15b80e8808f01142ca804300663f5c247802b1ab635740278e6701ca011c00ed107015e462c7938465003a01640ae84bb1faa3d4c3a283cf0391011e6ae8d5b0056010c0278e6701ca0ef40198fd7091e019c37086551f2209ac1388046809f21c480e91a4808b014c0de804380663f5c24780670056014c6ad8d5d0326068c0cf8f271f0603fc0218e6701ca05740b58f531fba01140e08097009e3f541e780891fbe02647e9809b080e143c0ad835d089a158a04dc07f0e56454487d9155255a060c13f8fe10ace217c2568fd8813300f40d1880b0132143c2958521053a084c02b86e10e6902660ad81570b0e0d74199801d0e5211340938bab06fa084c4cf409783563f7c044c5250b19013e1de8e6701ca356c6ae865500b2014c139847f1f22076c5b0826b008f3f2c10992411f91011601581a31e4e010c733816b1fba03940cf8f8300663f5c247806700a6356c6ae85a11fbe19540d580451faa0164139847f16c202b40748fcb04d6469c36f8fc8808b00ac0cf8f8303463c9c0218e6702d63f742d08fdf0b2a00f40198fd7008a011c7ec856709bd011e6ae802b1ab619540218e6701ca068c793819f1f0603fc0c980331fae123c033847b1cba13247e482130f62013c7e9404581ca123c0fd4043882e00aa019c02b082e00ac6ad8d5d006607bc79340339cce05ac04d402b808a3f54015803301d6399a019c045086a3f52015c02b008600cc733404382ae007404c40338056187c79380451faa05ac2188fdc805701147ea8089215e3c9c01585291fba05ac20e8e6680573b7c044804702aa00ac06380e11fae019c8578f27008621bc7c1819502aa03ec019801d0062036c7e981a90f623f2414a887d012d036e0aa802b078e0ee443340899dbe01147ea80470112036c0c98f270086143c070807d1ab610d4733806102d63f7429485210a4a3f5c7ef8335119a3f6404583d701da013c7e981d103620a2c02f8699042e1a32076c1931dbe3c9c02186471ab6357414a81d9034a03b41e38389076d03b67e98e230362) (ReplayFast.packedGroup 6 0x2db4190862d0aca0c8c007c00f16b90c8e505862d16ea193c064864709d211142e486c302361cd41f48da114ee418409b8024864303240c383210d361932190c669030e1984107c63516f507fe09387f4830f0b8c8858b3b0756198410780c50c8e061c06280c900e200bc3b58a9703fe009a107c6670192198432686310c6a307c1718b3b075632b419f910b036e40fa0c3c1b7207e061a0ecc6670cd203243308f8116120764532820f0c9a18d459f420f85b6486c90a836b106e03242a281b70646191c568821d0732083a0ecc6611672076419083238aa22c92190c2ed0cce3e0459c86691612032419089f903ce2cfc595877b0d1e0be408d8445036e1b12190c02f0aae2c720ecc66103b207944bd400f8c6e003a03ec07d09e1052603e8148863f01f4396400780fa001a18ec07d241d0c6603e8824862b01f464342ff80fa4aca17ac07d0d410bce03e869885e301f48aa401780fa005a175c07d23010b9603e912a859b01f486242b7856e373212bcba5142208cc589419998e20662068c3ed03ca054406841c596ea36545ac41198bbe04620a8c369009d04ae3328116819b07f47a840cb8196033442e41179826045c54d88730e22199c6018c07000a03241b592152436057c0ee819d165e095c2fa87a9038a15140db812b146e02cc0a88e3c825706dc48a82511bc2441c60881cf046639bc5ca4117822e04ac51b82cd122a301c0f3812105f21bec2fa8256859b301c0958a37021606dc388412b980e04ac08b8711000a0b343d281c50aae15445dd802f17bd0b363b982579996304212ac25504ae09646be42559a4e095469542b7824a32fa088c32302220552135c329245d098e89d8968846308c41a9834884630324118896284bb129406c424d99a230f40b28ca6847f050c2ea824d0196429a11dccd5017501d608d80748443475c6fc421d85b60dac32388c718f902c61648f23047628c202bc0570161080653c88d7012a2772040ca7110b101f603e86690101020e19091968103020403e866110121f9410081e501050206100808100fa198403e8005242a0774041c0831139080603e8661111107fe59d8a7113e1020e6658b1113d9020603e8661108101f603e883b0cca228a03fd153049a0b7c184407d9106020444b89ed0f1a1e2c34b807d0fe601fc0418831196a215203ec9ed0f1a1a1c03e87de8103220c3ef889713da1e34343807d0bb21fca03ec07d0102179203fc1ff00fe01f404083791cbe0e141c38803072a0b5c40c836b0f3e486c0a283cb11fe098c761408380fe020c33a89d910d507fe0db88a30cc621ea023c04709ca335c05d4047843a48a410086170c3602ec0ff80c9061a14141fd8221118e32f456887b5003a0d6c06288071d023fbc77b85f9157e011a110d08b09ae3a0a10ec2010c3602ec90d8e312115080616d822083ff02ec33481ff033b48541b58b3b07560974323819c83ff343c05d414b9ab2042e0ff90d902ba335c085820102962db2100cf0b04a2079c6b8866705aa050c7c0410b96da19840ff82510216050c86c410b84022f0410e80050192199c5a98f8117d2079c085421d800a03241008251242a0dac0af8de1167619845e086671f02308c2b18c4284030944010908b043a48540af81f3005a080210ec1ff21b2198401082510286032478581e7063107fe3338661032602740648251137621fc5b68c231a2a17d43d481ff040203148ec8be883ff199c33089bb032602746118d150ef61a3c2d680c904a23c440f8909703fe00947c081291f4a3caa100d21506d605be91b816e83b30324326834b0bfe33ca0cbc1970d7641ca0d3c3af01b106862eb91dc826b47ec13e4037806e131204dc48d098100de2ae802f1c3a185c2748457083609aa017c4e9056e00bc3b5855d1c3a0fdc01b845708be002432390ad0136106419d853f095e0c04923858f013f06dc1bb409b80be191c064815320720baa01bc02f0c5a0adc70e864709d225ca017c2b70c8e13a43168037005a0214017808f0c5500de0d38e1d07ee13a409a915b025e37b404f8647019218b401b809b195a426c1bb865119160e6204dc4e91c3a157416681a71bda027c15b86471a421dac0d38e1d246a13a409a83f722b604bc01b8ded013e157415b8647019218b410081d90c8e026c10e839103421dba10ec8112465080632782eb00121ce435641a7a2b6027c2ae876b09d2113c62d83f7034e193c3288201153a3ec411f83b70011069e3b582b70c8e13a4316880f0bb20b9204fd15b0c5a027c32382b709d2203c017921506f6069c0ec85fa813f48542ae876b0c8e0324274865104f6115c2278c5b1f6204ec004812f013e0ebc10e91bd0d5a0bae17583d722cd0bae1cc90c1001104ee14d813a85cb16d43f5801f08090b3620d87d0856f188c26242ad85e23c42152c44524362db214dc1530c8e10c420d921c852b476c7c04293997e330432a41898316418a061c44b18b6317c22b40558186015414d40d1851618240c4405981a2016454840d183ca0342148c4170dda09f2147ce11062505b61ce816c85170fb48e0860281a3078451340c58a120a2c53586610cd203142a88b5c818b38f40ae82611e32139426b82270b2637c47d883ff07ee06dc01280d114623784440828f0c2e07c426b8a3106d632f491b8435003a))) (q (ReplayFast.packedGroup 6 0x134118813500c62fbc3178a930052194c5fb81150f7624cc59182290a3a09e40c580a713c1018e317823114fe018c330862d0c5e2ecc54a81ff105d018e316862f0cc22a545c88261001e2ecc24a890d0f4a1d343af8099022d013601486530bfa18bc02c817b0efa07c41288207002a18b40318e1f18e636cc7058d770506123c10c804d0de605dc2df83f9093226720bbc62d0c5e44ec31b864d0f4a1dcc330899f0782270a031c063035e146c0148e051b46318c6b380a109220a0c10c82ea80b3005401486530bfa18bc02c817701a632b41618277039e352c28d8d3a82ef18b41fc8177133a02ec2d58499132200a432985fd0c5e273c1028e251a9610c435b81bf030e09da102c579136105de3168781005218bc89d857d0c9a1e943a686530bfa17741fc854902ee00944628091116505de317913b005205dc08590b7020625320bbc62f0b4e06dc2128377247d016602c8135a426269a02cc02900c6005432985fd01a632b4161827701ea10c402c8c491a86352c6958d271a7634dc45881af09221b7c8a8865680b318bc02c40f58052125a00ac60d0c5a184c2a285a7002a051c29e80f8814300a407a40158052028400a80f59162039c62a40a18a8a169c01486530bfa18bc67c8e1f01423334092850f0a2238142588177232605ec6a140a1820e18b43178fa3005218b4329862f0576312c8da8dc91a86486413e8377004e1ada00ac5450c5a18bc00a8c73042a3104248859701ea30f40838fa3027e46d46308193014230e207ac12509f21444630841b18c5005614980150e8a469c8c785450b4e00a4306862d0c5e184c15d80f90a1e14f429c812501ea365c15b927b020e312c020826f1a5d03d601486530bfa18bc1b9826b061a03d409a8cbb041232ca07ac0d301ea0812149c0290a8a169c32985fd0c5a18bc6d98d01057603e46e8850f06e60494135830d02a6334c6bb83130392352a07ac62f01ea00f401d803f086232bc2b68c82842b18b42d38f2a81a708540698c490432348a069c21f01a508560148c551a5608546ab41cb8c5e073a0a0c0290ca618bc0e5814084ab00a412a8c8d1906094c644426f843e47a2120c1251975058e0b18db6837731846318c49058e31320b1c0291b3e368c69582c71aad037601480e301ba3232025c0f518c2012c624414195be07c209ac62d0c5e0a3a07dc05f005218b4329862f03e205ec44d840108fa04d207ac041007e34da072c62f04a2073a05fc4750c8900ae316862f0056151c3f681e508ea2fba014c1410c1a185415d802901ca0f241e38163066e0ce414b80bf02ad039607a81ba81c300fc2128437086216841378dc31b9236fc6e8851b01ca0f3c674831901f6055a014c2410596064c07a82bb028218bc1bb8ce1038217cc6ea80e1192219fc13682931b9a109421b8dc31b9203945a4801d052e00a2149c2bb052503863178377057603841498dcc81c3165421284370862168423b8dc901c236fa149c65302ca05ac674861f0525090615d81410c5a0f2412042cb857605043168435087a10a421d841705960f242058dcc85970aec31783771262353c49b8dcc848306dc2058240858b074c010839a857718bc06042b38e660bd2076c62f03e203b20b1c62d0ca618bc09f8162805300a484042ad8c5a149c0858a1884df10dc21884251b8637246de8dbe841b1adc657416382c60a4a0a0c141041a00a431781f104da0ddc35b80f50c1a18543d683370169083631780c1005207c4162820d0d6e09ba106c0290c5e03040f882c5041a09be6498d2e841b00a43178070839f01c435b41418282329414b820d226232b4018855f01920a5c01481cf001e1e9437b826f1676050c3ba426f8c5e09ba0e7c0c9005218bc35b826d079234ba0a0c29700520834898801f0062324c064850f0c5a18bc0a082b6820b029c08281ce854735fc05d4295818a06020c1c1831e2109ce37b8667055903f689d80fc84df199c2cd82951e21099e7178e3304de09ea10ec9cf03c630ba107c2cb24fd02ae692924f003e02ac09a41d98cc6199c4e7418785423e9c2f540718cc203fa007c6610cd2199c0388b6f00e203240c386690cc2003a0c3c071030e19a4330884303b21a6c5ba8647019218b4274802f088a1b0c505811b07d2368453b8131026e135c3b583f70376441c76080250a321ce418841d98cd203243308071041e1932038c18703b219a4330832100e208743ea8267059e033a133c26709ae03240138a31059217640db84bf0545099e1b582c90bb200bc12884d3034206dc09f86c703720f1413982670caa30f46668cc319760184072828505761bac159800704ee006466942b39c22081c0c78cb31956045c10c84b4843b01c4190855f019219840c381d9064201c41598647065e06dc6e7832d004a0c8c0af821d09d22592197c0c906d603f407f81f11a92351c3b242b38a1e0324197836b01fa03fc0f884d30bae06dc13982b30caa1f2c0929162865f151419681b7022e0cbc3e2889f0ff220b4425432f8a8a0cb40db84d7065e0f2c2d383af0b990cbe26b80250192306c71c821d01f90cb668c9157183606e40d0875b07950c8e06480fc80e3199c3308071147e042c74940718642199c064866100e2193431a8c1e80e300bc0384321818a03242be864c830f19a40648661030e) (q (ReplayFast.packedGroup 6 0x318c0148c550c5e47f40f88c390746094406f889308d6016c3488633187a1c9c635804900c500ae00386150c5e01f41c0802b008200a43298c4904ee072a015c615000e01f41c0838b00560184029409b805209046d74061810e001c26d825d04fe13443ec842b09ae007c014862d0ca618bc07d8adf01a6028438b82550dd2250449d89470aa636ba029c0070ca601f41c0802900c209dc02981cb1a55014e30a838b0142014c04d40a1807a00ec01f8c8319fe32ba029c2830052194c13b801f01a622c40b9862f00ee1a2437882bd077a2b1433480528137007c0698d5f1aa60a14691803f04a61ba2030c6150c5e010670887768057018430a8013003e001c03e8381071600a4020802b116210fc04d80a11ace358c6b78d5f1ad6123c142846705fe06b41c98cde814318bc10c82830d264aac128868903e21bc415e83bd039609b204dc013087e007c003807d070200a46d58da31b3e366c6be8da71aae123c144846705fe06b41c98ce4808300f4020803b198e33fc64b407d8052194c2fe802b89ae409c003401f8056007c009860d0c26013403e820b00620dc203ec437003d013626b8591000d00ae00f84d7000e16440148653195a050413b801f086e032426b80130c1a184c29f83291b9a0ab4076401f802600a431686530bfa081c0fc822d195a09dc00f8035038603240e58c491a8634ac69d8c811a4e34bc030848f05020ca41928cdb1a6606b436f82ff22a21194200804b1a6e195c1e78148802700a4329862f002610842fe802b040e32b403e8c48805700ac00982bb19c20f1462c402b800e00a432984210bfa183430a802b067e14d419e860e8057004c014862f1a064752009c421002500561b78dba802700a432985fd1162109420d80131bf636bc70d8041002a351c07a826f04921a2470986f103aa061c6c74015805236bc329862f03e20cc412886931ae5004e009804d0a1e0494014841b084a00ac316862f002a07c4708824d1bfe026c02d83a281371044053829e802b004c01486530bfa18bc00a818700fb09dc0e740158056059466d4013809a143c20d84250056004c0928029116218b4317807d0e8a469c00a807702ca093406980c1051e33a2009c0290ca6004c2fe407d805222c4317807d03e2094400a80a1013600a46d588cf1b4d028601480a0802b010400a405980520164050cd9f0d26358a02cc0291162016404dc6931ad6233c6b7407d8096026c050807c813700a44588df71be612342ce84c0809b00a420d84251162194c2fe802b0c5a18bc3be82c3247205ec02580d300ee1a2c2f0804d0a8e00a4458804b01a601dc34585e1009a165403e80a1013637da050c0291162034c03b868b0bc2233c0b28cf880fb059467a404d9bf6386c4678e128057001c01486530a6a10842fe833d0ef900560b28cf0800f001c21b800709ae18343168613014214e407c80070be238940508e09093600546f381b1005236bc142804d01c601840038e2700fa03842e080411ae60c74656814101e90056309860d014214e400384d7002a01340308029005617c407b8e251b5e3824713849f01c60a1c08a8cfd0a3606bc1598768822b0c9c16240f78c5a03e2015c6130c1a028429c8007002a013407084d7005218b421685470056367c10c8d37222a358a070c42d1bf502862108006802b001c00a80a101ee135c0e040a18996135c01480f707961834316862f0c2606f468681a702b610dc2108538802b18343098015014214f200ac007002a001c31682bb081e3732026c0070c1a184c02680e118de14f400a40e1800e18b4207804d0143001c20f8dd2809b001c0268063886e31ba026c02918aa18b4329862f002a143c0928c3d020e46d46258c3904fa312412c84d70f29005631684d701f1001e031800705763162003c063000e0134620801518de14a4631806718d631cc24880a10a1e18bc0708c610cae45441b983270652045462e40e1802a018c2188c6e80c7001c00a80290ca617f4458806301c20aec014862f02ee109420d8daf1c4a37346fd849106e609ac02083271ae606ac6f341778576143c014860d0c2614e421881771b8636fc6cb83cf00820a7410f82191a5e081c00e4177805218bc1b98327065205dc6f78d9f1bfa37646b1848f050a06c410c831e82ef00a402081771c16368c6ee8d67092206ae0d8828504320c720bbc04100c200a42478657079e454414e8147022a36cc10c8d76828f00a46af82191b35045601481b1062a0bc41428d5681c30aec01488b10a1e18bc70d8e1f1b9214a4702849b08620dcc6fb832706521da46f18d6f22a20c52031c60d0c26150a003c02900c622c4030804d002a18bc15d80071b5e37342d38e1b1c4a33f441c8373065212446f38d7303620a140e9839b0432042c1754007857600a403188b100c20134316862f0ac616540708ce919ca33e4680837709220f142608ced0e820a1400340e18c5a158c15d80290ca617f4317815b0c3e055c18680311c2207e40698099042606dc1bb826d01c2007204cc029195e32ec0e48cb280c700a402680150c5a31546358c73188231bc0508491084a318c03382bb0ac648f462c8595188a20e426081ab18ba1d0414282f280b300a46d58c550492369a026c1470c1a184c2a180150052194c2fe85dd0c5e01640ee81f11c22) (ReplayFast.packedGroup 6 0x3cfa05fcaa3138205440508b3722ba2dcc5f78a6701c22bbc90d836b01c624840698c3b017e158c1b140e38236004c0bc819681c3028459b82d7185e0e745338bef002645745b98663182e1e4c0db892081bb0c340a882710175028602080dd1546028449081211486193c8ae8b73009a2e7404a80e301c22bbc27b87d281c3067c88582e30756191c8cb8ac081bb45745b980dd00820382071ca671856193c617804d131624d43b1866d223e02ea070d061123a0b740708aed0da2073424340e185ba39dc5218921173a025402b891d13820b7432781391bc21f2c8dc8935047200d4231845f0bf2393c77040df985e43b406ed10d077a034e0db8b72816305444e040a1a1ea01048e4409f826e1f6c10191a0801b04dc3ed841308ae178c6e0800c813704a455a409983d622fa043c1e705f101d68ed91ed03ba01d203eca3916b5001e00380b080ef001c1234063800e05fa030c00720e1017e00387ea80b7001c5664059800e1cd202ac0070cf9014e003884880a3001c1f0404d800e1d92025c00720390126003920c8083001c2b2403d800e17da01dc0070ca900c6003862a804300c4113803b00423a4a01dc2270ed600f42c681d31cd600ec037403d9cd601e401e8054807f2abc16a8b44807b0ec473585d700621dac2c687cb058a00ee20b8414806313441fd803b0bb632e401e84170ed60ed42b080a5037e00c40fa8b6d000e28c440d92990bf500c601e803b0bb632e41fd80a51b0a00c45b38621095100f601d85db1972105c1fd876b076a15842c685db007a105465e403d83a603cc1cd800f0f4a1dcc59581dd07f900ee735910703bd00e6003803709d21cd200ac7050dda009c7df40138026045c00a8edd0cca06dc5b2402b800e3c8a00ac7110026005200cc007029900564d88c05002a2a640f28019019200ac5968913024247b437d85f51996303a015c913002a2a6400c910b02e6032460289b103ca090a014c6fb0bea2cac05d401f87da36943014019802600645718c051362498c6074019802a004c54c401580263b7400989b11226301400a82ab003228d40f182b1003e2e4c0d09061181e17744b78b2c803f02544d8801f17720fb409188770ef219bc0cd401f812a26c40f1859510d221b427283e91c52303c43b84732296070c3bc848d088e19bc260819b0e8a047c08e801680330054155801302562d944d88151180a176426b85fd0bba02ec00c88450606303c0ed83990eae007a00cc01302562d9405d84d70bb217f42ee89b10052301200ac01302562d944d88c05002a00642ec84d7059228c42ee80bb0053303c5ff875701560674571401f86d62b8a00cc4cf108a0c0c51882c903b60bba00ac0131362244c6028a3503c6303c2d68015172641845818b2c802b025452f83e907da13945dc40138cc2045a003c0130052194c2fe843b000d004e00386530c5e004c02881f1113607341874013800e10f400a801f024a143c00c80130c5a18bc35980f90c5e027a00fc019000e00a4329862f1a8e1adc20b827c802b001c8dc86530052005413e80190c5e083200cc007002603c400380290ca618bc1488417086a0ddc36a80fc802b105c00340138576004c003860d0c5a18bc3098429087a373407c850f0a7e0adc083923a802717c4003843d000e169c07884b30032360400a8dc30026044c00e40158852001a009c00701e200a46cb8dc901ce165424784c10e8e1bc4376885b1a5d001e014862d0ca618bc00380130072143c00a803b09ae157c2c485fd087e0a9c2e181b518a204fc5628377056d00560158039003e1854317803d02122b1400a403d805200ac6cd801f1abe0a0c62e80e3028e18b431783bd07960af437791a725561fbc01e8d33051e330a015c039002600a4316862f0076135c2af843f005607c40bd8e1111fa017c1d180a7236a47f401c855f0a1e026c009860d0c5a18bc309837103a20c341de8317003e0d9a015c03b003e034c01f861500560e3401c801f0c5e04241cb403f803e034c014862d0c5e0f2c0db8373027e084c1868099187900ee00380290ca600ec81385fc8077445c0034039809a001c01486531be217f2015c0070052194c0878007205200ac01d8357000e004c01c843e8077001c01584ab10ca234201cc55f11a100ae00f80130052010401d803901a6012c01f88b1087e01dc34585e100b2094401580610092143c14681cb1a75012600385a10c5a158a015c02b007e194c01485fd000e12cc150885e807f00ac01d80390096007c0698041000e021c009802909b6135c268825d0be209fc2c8850f007e012412886e902c5012611f80ee807f007c069801300520374030828d1b4634ec0248c98807300ac01d8041000e007c014862f23fa07c41d182510072016c01f84d7086e1644287809b0d2635cc0928cb2807f004c00380290ca617f421f80190b42414201dc02b085a18b4329862f00a600a4020801f01a6004c01d8da31ace34ec141803f01ca1ba201dc029085a001c01586530bfa006415084b3008222c442f801f01a6001c0308063007600fc6414063851a143c5704061803e034c0148da71ad634fc64e8283007e012612c86e8808300ac00380290ca6010421680490bf9014e0bd91fd090a23f2020c013003e319c0038c610082034c0dd8c77009312cc4ba40418026)))) (q (q (ReplayFast.packedGroup 6 0xe40f180bb19aa1dc43bd87010d0e171c57b921502be486c1b5835b00461b4409e910715a200740108ba5012a01ac77281851c6900d60db8814806747240028035002a3084327804d007a00145d28039179e0fb4526892b012a015c4e581e305ba010c019800114fa0c047288ed4807b193c3e584e5123a09942e98169085d00d600291c9125647bc0f880391f0e29340f08151002a3084327804d174a02540138561015e030c0b48ed0804f00145e782c101a1009600287f1007100560028663186d004632782e30061003e90a921b246e32a2002c005002a2eb401380050cc22914616800f002200540568013006a00948a28b9f03e233dc04a844908be3bcc18084451d2500d6010800e802303140078027002a00840128cf7000a00843338025228a004c22f8661185a291460c8b9f0ac23b9a007c035002a009c00780110cc2001426b855f111637942d385990b12346c75888bd075a314201ac005002a02b401a866112460ae45524035800a1ef2007c015006a031400787a50e9a02b400286611a36248c5e38bf1092a398c2d88aa4806b005433080ad018a0014700864d0f4a1d344918bc701222fc2013c661002a009c01e800f0f4a1d340028bc71246379401a403d8cc200140138bc7002a248c056821b15e100d672b8012804f19840028015111600440138aa5124602b401b856100422fc40128a73188e38440fa81891671009e10180b30042491c0124015802200140db8d1a80233a4c002c15d000a176400886210f960052008c261006a005400787a50ee600f40138011004a07742de83e91a26422a01ece3b00da48a201ac00f0f4a1bdc3b9801500d2046c01a844f07d21ffc02385b6806b009c01a803d002a0044028802500d2009c09786b91a263d62034c035002a009c00787a50ee611341f487ff1f0e0794334898480a3077401ac00f0f4a1dcc2de83e9002a344c6658b6b004f003c3d287730022009c00a8005006a004400a8027001e1e943b981dd0b7a0fa468985b90c0e09ca023c60704e900d60ee802f06d62cac023401584c201c47ba800f0f4a1dcc00a81dd00e201a433480111d350056002801100e2014416d83090f3e2db40128e450bb232f400a80350c020ea405e8796806b117c01a81a3011d0056065801480a30014008802500e2176402883770732105c8d8905d04f901c60088027001e1e943b981dd1996446c0ee800505921764008807124360dac11280cf21f200ea038c00f0f4a1dcc11e81271b0d00f60f28c708023001401e801104c2003c3d2870b0dee01d433086690032012c0338b08807b008400882ed04c2003c3d287a9000a00f4181804100e20ddc039846f20ba02161cc804c80e70bb437b88d51b0e47b40f2897680e30c0c2688021027e176c02582c90bfa0d0c0ed8306807b134400285db21160b242fe8d3503790046130800f0f4a1e143b98005007a0b6c010801107ea01c40398a7d24364242039c3f51f3d01c62d68ccb03ba0c240fb8a7c802300f41308005001e1e943b98011199607743c285ad0ffe0fa40fb921511d618445b64011802200f4130819d2121004601e8815099e0014010826100e6021400880a50bb601c42409105095a022c47f87968117485476040718026003c3d2874d000a0fa403880c51b8a446a008c03d000a00841308073010a02642ed8b0d0022040440a401183ba003c3d28773002102163ee836b212101ce00285db010a022c3c78d3d197901c614d813d02cd00f6130800f0f4a1e143b987a9000a176c7c3823d0b5a1ffc0ee83e903ee01c484282c90bf6083c48882290bba279c2fe8441098e00f40d3800880e3099c002c66100e2293c0388073000a003c3d28773014248540ee8b2b1865028603980050192003c3d2838f0ee603fc1e6407180e6001400787a50ee6332c0ee921500e102761b581b71c7239e2039c09d0aea098406480a10ee6042c1c784d7014619a403940a3809a028c3ff909081471194085859507d23a44308841708820f9c21c848f079e12e43a291510812335463840a18f4a003c130407380e6421405a800f0f4a1dcc0068f75014244bc84840a192fa27ec68a8b4a801b1f24006409d813a003c3d287730cd2198405440738296193c03980a1016a060400782e30f4a1dcc302869a81430a54039c0730042027400787a50ee600940ee85bd07d2158462383651bc240d2039cf750cc213d43348a0b01aa027400787a5071e41e410890610cc20712006c5610019019e0338651059209f420b80670ca20b2413b91e304fa028c081825105de01cc15a8065050646dc1de83c50a3e002411b8c9b2356466466e848b0599019e5688067059201ce1cc80c90026193c0db83cb016e260c05180a70a3e163c10b4067877a0f1411a80090792110421c806704a20bbc14291990142326c8d5848b00e60b92050c64f0042029c3dc90670626250a04dc2ed018100e6749915d01a600e40508b37185e248405f8bc50252004c0bc84e30162026c32d8a52817f004c01c82ed0182028459b8921024247b437e866f0dea420c7498c2f02f22ad458b865b20e62fba01cc0bf00262a8c4e0815122ba2dcc0508b37185e037c49081791d26157c01c8aef073a0e0c38686a50b8e02ea01cc64705b6486c1b5921502be05147c48ad11a22394c01c81651302) (q (ReplayFast.packedGroup 6 0x35c65e85a515da3b140e682690dc6013467b81f311fa0354755832a81df2ac40a68f5c81130154014811b036e0c5c90d80bd004e0f1406e400b80aa06dc18b811b011203bc1e2830b15a2002a077c08900aa046c0db83172436055417083c50609022603b80550052046c0db8317243602f40138089079203bc0ab814d02c204440c683090176383c0fe861902d639a20b0d227093a2b44184415781de046c02a81b7062e01dc90d88bd10de4a0429d40ef8236015401481b7062e06e403b921b017a009c076815b029e03bc0a68aed0cf61bb405d81fd1eaa05ac72140ef869e127421185a68113486c05e808181ba009a03bc02900aa06dc18b808f0236486c05e80271e6e01dc1ca808100e2004c0bc91270e1a1a940b680ba810301dc02a811b036e0c5c1e28ab080ef035c02a81b7062e32f40ab8055036e0c5c08d807715da22f476282690da2062a03bc055036e0c5c2d083cb0236486c0148f37029a01dc24e841715a20c247c28cc902c23ad40ca8f4080ef0154014811b036e0c5c90d80ef0102168406b815b022202240c685350a6e0c2421f800700ed055e02a81b7062e00a408d921b017a009c1e480dc805306dc02a8029062d02e646980b88053046c00381b70246462490d8029008e030c01c8015035202ea06bc0d70c4619440db80550236135c18b83050bda2b441e283c91a7a3e9c18840d7836e015408d8007062e1b8c2f64055836e046c222805506ca158471884ed02ae10d400540558042001c08d844506ca0ffc1fb85611c62093c78c83c50c361884312844b0f0621f402a8593002a10d406b824b032229b40b08c3e824345cc090917e82ff01b4090804682f700e40f2815d039d05968038e7f02ca187c7af4099a0ee02642b980a08023191c00840ff807213ac07f4177807200d408b90fe82770324131405d80ba04ea040c5a3010105ce0a885c682db054418d416782a238520b1c1dd242a073a0aec00720f104568b981150f9d053604780bd073a01c20a5cb1113590526045917322ee16ac1734147801200e2018c5b5006105160f39161010d05067ce80de825b43dc7f380678b761d54303911880132db40a08f7500ce157c009812d001203f426b81450ae2169a0a2c6810029002626b85d722ae418405d85710d922cac3b890830f4e11040048cbc828304b40cc8037004211146f6810301fa046c559809503361afc09ec69f022d04b60339079025a04de05d8b2b158a45a2096c11b088a049c7ba40eb8b5602ea033c0670206033e0f1819881570fa4042406796da17640ee80bb0b5606640f29079002600dc7ba84e309ae157c03387790ce61dc42f480ab04ee17f411485dd0ba20052055c5d904f602ac8ab80fd0c06046c7be40ab8b122182033c06700f202ac1f48676815735fc05d40679eea019c05d8d7f07d22db407e80858abe455c30884d71d22175c82d90451f8243244af4067878202ea031c4490025001633180048097034c36980a502da022a003c01500720b242ec806309a217f42ee800717b603ac107400780c613440038067059215dc02580d700420f140428b69118e07b40eb898324360b6c81981c7067502160318067059217642bb804b078a030414880848097002402540678072018c26882c90bb217f495a85dd12ea17ec02681dd025a0022031c2c90bb202ac51884db00ce3494265887500c5019e2ec806681570b242ec80cf054e34d409b83ab00ce02aa09bc041077503ae11480ea819f033c2ec82c900c6035c7d38da90075018e2ec806280cf019c01d41338cc60242097c5ad1f35005600a9090800b00145df40dd800a037201cc005007104ae00289fc807f001401f4129800a0872092c0050305047e0028256823b00141004117800a08ea08ac0050265044e0028e74821f00142b740db800a036a086c005036503a600280e880f3001403c404f800a013a063c005018d02ee00280ba821700142804109800a24e2083c0050819040e00291c28203001422940ff800a276a07ec00521b903ee002865c81ef00146f440f5800a2812079c005117103c60028d9881df001442b40ed800a2ec2072c00515b9038e0028b2281c300145f340df800a2c1a06ac0051709034e0028ac8819700145c740c5800a2d32061c005116902fe0028a5a817b001456940b7800a273a05ac005143d02ce0028a3c8163001450440ad800a2942054c00515d1029e0028b80814b00145d440a3800a2d12050c00517f502660028c248123001457d408f800a2f4a045c005162501d600289f680e7001455c4071800a2c6a036c005155d01ae00289e880d300144714051800a25e2023c005125d010e0028a2a806b00144ee4033800a261a014c00511b5009e002899c804700144284015800a005401a892a802b001401185d90592009c5a08013032605e400a8c210f2e34d487080ab1026012a013c035000a00a47c380230c9e012c5d280331396009c01c40338c9e13140114029902a00140118029007207ac0f681dd0c9e004c44c81b70096214c5d28bcf09c6010c1454029800a004c44c8aed102a008c0db82e91aca2f3c271864f00522e9408d803907da180c3a885f5054500a60258023800a00cc5a08a4d00463e1c01c81e7008e00a48ed4047800a0434011c005006a24ac4e5815100662d0452683bd186e) (ReplayFast.packedGroup 6 0x1c2008723014a45dc08f808b1fd23fac31e8fed07de0fac24684b90e8a005c16c87208033004426b8007004e054404080bd0a1648540af8cf71bc21b4404e80fb1fda360c02680d508021c8c7f484671fd5000e008800705ba00946d640018022001c1a0836b0006023c05a8027017a3cac005803903c60064076814f003e01c4012878920c2015c089800121b63ab200fc0391c561c0c3b98116803300e405e8011000e02d4047800500e202ec66a817502e5000e008836b0032007c00180e11bae158c0958013013216340ad8f728057028409a804301c6078c05c400380720044005836b000e02ec001806b140e039440e8cd48007001c1b58003017600e4015813500ba010a015c00b0026152c0f4858a800700e405d85ab015a02dc04880a103fa152c24c8167014a000c026401f80220dac0038005003e024405182d70072016c00980bb0b562cac27180452199007e0088007000a0dac1a08015003e002c01c80130b5a138c05d85df1cc2471c055804a803f00140598f810152025c05d40198032046c091802b0cc6007a019c07300ea06a4028401f808e00540088007000a028c1b58091015a08cc03f803300de00e402d801e806717b456882be803f02946fc801f0ee202348cf84a7034900ae008801902460dac0878663008e02440508025014600ac3ac919b002500ae27083bf01d600e200cc0bb0022198c00380ad016e004c3df87510bea335401c4011806600640088f75014e3b4c01580df028e0404270863d007200dc3a580eb192900de0a3883f020100ae7ba8041000a01f427080b100223b4c00c8039004a079c07990f700ce13fa00cc01100663dd4769803907da049c062802b003202c406781368057037c0158ed280673dd4019801120f200440e7814706b20402019cf75008200440ae8f9d00570b540f7814719f60402008c0111eea005401c802b01fa051c902810080572db40a3810109c2010442281050c46004c5598c8f0056029c06f857902f215ac3b081230e9e33aa015c0131f3a05e481c9242802300440158103033219941579061007204a47ce8817002900ae01c8033016200440f1802b01be005401b808d16da175c2698489090a0fa4220814b18d900de058803303c600ac06f823304be04f4373402ba0c2004601c8f75002203140a38101017616ac4ff8498803f08cc11040118cca00440cc80ad008e029404a80a7055e00e4094810701d6297a008c199004a004405280a7015a023c05182af007204a412d80148023040c0a381010cca03f47ba8015007227fc0678862800b00940158147000a00e401b801105da00240058013003e034c06a811509c61bd48b880ba803f002c01c8009003e02d406890b6803f002c01c800903ce007c16980bd07da04b200fc03903ce002c004801f05ee3cdc08584f6803f0fb417b90f70dfa19cc00f400580560024008803705da3cac01c81cf000a016437d86fd0bea19cc00f8bb4800b001436340378c8e0b8c0a3910b213e0eac041833f02a6062a008c011028e0b740048dad117605a2008c64f00123dc483c8b530016013400980ff1fce1d442fa8176801301a401b801101b6018402d855d13c602ec01c800900ee1b0c1f4806c80ef088c0f189d480db00e401e8015023242dc04b805080d3157403089e3007202ec2d58021006e01b422286c30026046c1f485bb0ee21de400485e90cde00f40118015231245fc684806880db157403089e30176008401b8039044627545da90d919aa1de4338806d223a018c00a406d8aba13a41f4844e80c3030405d8011006e00e40e78147006a0184024c0490cc6088c11780a880c31b0c00583e91b3900d601c90ff017e00d4036805d8352005202cc2f905ee05441698a06805f177c07840118c8e00bc2748011054a37b409c813100b248540a3405b825202b202cc0c900b2410c02acad1073100fe8b98121010d004601f8039001206dc008802f0236275401c80c916a6051400a403f8022017470e4011819213a4222844d00720fa402a803f00b600442d48b5303ce16ec3bd868f010e0494331817e80b7016c5a980390192079c331836d014500fe02a84e9089a0fa401c84450192009402d8b530cc6079c01f84d880b700e40648f1111ce3e0202ac445005e2752029c0f70cc604aa024c091045e02da012c0250082050a012c02500aa009402480390082014c35e8129014a00540c085450026016c273854b011e13ac321809e80a7009401c806d013601240f380a50082014c00a854500c2023c08384fa80c300542758f070c16046c009860908aa12846c64055802606dc07e805500b700e40db80090201015600a8449007201040c080490a1e42ac3b0869f0cca06dc0678c6d09d627fa012c041004901260208103036e01044ea402980522cea018c429009e1044257807b1836441400a81b901b214b4299841b010a02bc02a90b900920184154805b048a0b74018405583720f14277838110ea255c04986d280474264011819a805304bc00a402380ea0254045400b836e015408d85950052008c0138151062e486c04780bd00ee002c2af80ed029e02240ad85a501de0f2406b8071029a38ac7b48f651eb61c0c2bf80e70e1613041c192590e820a0438440d78236015401481b7062e486c05e800b0abe03b40a7808902b6))) (q (ReplayFast.packedGroup 5 0x17a002c0150002002400c801b0042000c8a28e0f02b202ec01c800522a60fa4008801f016e03dc04880f10199000e00e80190612009c00180010012006c01083091f42056400980990b1a005c00740278002006400d80211f4200e405d85ab000a0fa400a80130022007c052804700b623ea00fc5df02e200ca008d0b7015a046403540058002139400c801b21b20044002401d8002002400c801b02b21e8405d804f004218a416e82df1c8e004400e801f1f420bf4759822b1da203d40fe80da803f0004010801900360b7416f87a11b8218a472380110b0a007686c9145000b0014009401b800200840128e3b1212371c17d898c803300040038904802300040108016801f00e400080091d7a3b6c07a80db03c6053c0214005800200240ac80990b1a063c75e8ecd02f203a2001c00103f6010401e4001801e3cac000812700050006000800f16a5000e000800f16a6000c1a08011000e275411181e105f21bec2fa80050071005e4ea90d9012a2ed2007c00f036e0042007c0110002001c0e781f1002e02bc063811d001e042200bc00b0bae04fc658803a80070004008800703e2000400b8b53002e000c0088007003207844ea401980060544698804d0006054400b80010032140c78e401982363cac5da80d10071005e001815100020044005817b1e3a06dc09f400f80720544008800b05f21bec2fa8005a1a202ea001c2230022001c0008003001606dc06190ff000a014416a81cf05ee1bf433790990025000e0008011000e009c09a82230016073c0db854b09c243fc06184fd0d0a1d54169868f02760be2000c0010006003c111801901f205440089215003239642b180531ec1003e00182230002000c00880170fd20544007801c802f006407c80190022486c08d800700363cac059851301c2138401c801709f9006e87880190022486c08d80070cc602b405b80a11652005c01c40198022001c0028019005a006c0be81f30f3d00660088007003205bc90a400f801e043200cc04f045604340ec800f81ba04ca001c0010022001c001855f036e135c6d682e105b60a640188155244d000e0008003007200440038019001e06dc6d6862305a2013400f83ed002a0c3408785ad0056152c8d9401f809e032c36980a522ee007c045400f809e000400c80390022002c003800f00d6281c0728ceb002f1d442fa8116801f00040089215001e0154026400f8022001c90a8cf702be378490d9089002a000491b801d00ca070c26b86d1013a003c1ca8163003200e420080170086038c065823307da3fa200bc0150072004400584e108b6138401c80150b5a004426b85950002) (q (ReplayFast.packedGroup 3 0x2400282ed009e001c0004005800a000c012814080130024000800500060094010800d16d900260019078800f13ac0018039033205ec1b6400580062db40018001001239c478c4003800a000c00381cf017600e42d585b90ef61a3c01a805900160122002c0070006073c01c80150192001c05d85ab000616e43b8877b0bd21a3c00280131a0a345c014802e800b000401091770292009401f40038002008401c8003242a486c1b5819d245207740038cf7017616ac568801308be005408d804f0002008400485b90ef201e433781650046018c8bf4003800e000400486490032006c00e800319ee001432786b50896) (ReplayFast.packedGroup 0 0x316da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42690 : (runProg 6 (evenMask 217) (s42690,get4 s42690 0) p42690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h80 h84 h94 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u124 124),Z7743,(R u1 Z4 1)⟩,⟨Z940,Z5240,Z940,Z940⟩,⟨(R Z1763 u114 114),(R (R Z5821 u109 109) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6040,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3341,Z6844,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z5019 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R Z5515 u114 114),Z1328,Z1328⟩,⟨(R (R Z2162 u46 46) u58 58),Z6222,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3572,Z7024,Z3572,Z3572⟩⟩,⟨⟨Z620,(R Z5120 u84 84),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5652 u124 124) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6454,Z2423,Z2423⟩,⟨Z3792,Z7320,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z5276 u127 127),Z984,Z984⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5848 u117 117) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R (R Z4730 u124 124) u127 127),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5402 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6084,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5045 u114 114) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1369,Z5552,Z1369,Z1369⟩,⟨Z2219,Z6292,Z2219,Z2219⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩,⟨⟨Z683,(R (R Z5157 u84 84) u109 109),Z683,Z683⟩,⟨Z1569,(R (R Z5745 u115 115) u124 124),Z1569,Z1569⟩,⟨(R u80 Z2487 80),Z6504,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3854,Z7503,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4467 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R Z5299 u114 114) u117 117),Z1051,Z1051⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4928,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1210,(R Z5437 u114 114),Z1210,Z1210⟩,⟨(R (R Z2055 u36 36) u56 56),Z6132,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3455,Z6919,Z3455,Z3455⟩⟩,⟨⟨(R Z490 u76 76),(R Z5066 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1394,(R (R Z5582 u117 117) u124 124),Z1394,Z1394⟩,⟨Z2240,Z6380,Z2240,Z2240⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u64 Z1615 64),(R Z5773 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2632,Z6540,Z2632,Z2632⟩,⟨(R Z4116 u124 124),Z7553,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5336 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5998,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6802,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4970,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3522,Z6965,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z550 12),(R Z5091 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u12 Z1410 12),(R (R Z5627 u109 109) u115 115),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u100 Z2279 100),Z6416,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3737,Z7253,Z3737,Z3737⟩⟩,⟨⟨Z875,Z5209,Z875,Z875⟩,⟨(R u65 Z1701 65),(R Z5796 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,Z6580,Z2837,Z2837⟩,⟨(R (R Z4184 u84 84) u124 124),Z7596,(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4311 u127 127),Z7763,(R u1 Z10 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5245 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1788 u36 36),(R (R (R Z5828 u109 109) u115 115) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2947 57),Z6638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4691 u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5380 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z6054,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z5025 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5520 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2185 u110 110),Z6244,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3589,Z7040,Z3589,Z3589⟩⟩,⟨⟨Z631,(R (R Z5126 u84 84) u127 127),Z631,Z631⟩,⟨Z1487,(R Z5717 u109 109),Z1487,Z1487⟩,⟨Z2432,Z6468,Z2432,Z2432⟩,⟨Z3806,Z7358,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4404 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5281 u117 117),Z1023,Z1023⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2963 121),Z6700,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4905 u84 84),Z294,Z294⟩,⟨Z1177,(R (R Z5411 u115 115) u127 127),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩,⟨⟨Z459,(R (R Z5050 u115 115) u127 127),Z459,Z459⟩,⟨Z1375,(R (R Z5561 u109 109) u115 115),Z1375,Z1375⟩,⟨Z2224,Z6356,Z2224,Z2224⟩,⟨Z3642,Z7101,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5164 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R (R Z5752 u124 124) u127 127),Z1579,Z1579⟩,⟨Z2507,Z6512,Z2507,Z2507⟩,⟨Z3862,Z7516,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4550 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5305 u115 115) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1879,Z5974,Z1879,Z1879⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z6755,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4936 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R Z5462 u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z2061 100),Z6144,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3489,Z6923,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5072 u84 84) u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1398,(R Z5602 u114 114),Z1398,Z1398⟩,⟨Z2245,Z6388,Z2245,Z2245⟩,⟨Z3696,Z7206,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5186 u84 84) u115 115) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1649 80),(R (R Z5779 u115 115) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2731,Z6550,Z2731,Z2731⟩,⟨(R Z4123 u84 84),Z7568,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4641 u109 109) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z5342,Z1109,Z1109⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6809,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4982,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5492 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6194,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5100 u84 84) u124 124),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1414 12),(R Z5632 u114 114),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6424,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3755,Z7262,Z3755,Z3755⟩⟩,⟨⟨Z885,(R Z5220 u124 124),Z885,Z885⟩,⟨Z1712,(R Z5801 u127 127),Z1712,Z1712⟩,⟨(R Z2850 u56 56),Z6588,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4190,Z7644,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4354 u117 117),Z7791,(R u1 Z15 1)⟩,⟨Z971,(R Z5266 u124 124),Z971,Z971⟩,⟨(R u100 Z1793 100),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z263,(R (R Z4706 u115 115) u127 127),Z263,Z263⟩,⟨(R u7 Z1148 7),(R Z5384 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6062,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5032 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R Z5538 u117 117),Z1347,Z1347⟩,⟨Z2194,Z6256,Z2194,Z2194⟩,⟨Z3595,Z7047,Z3595,Z3595⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5146 u84 84) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1498 u94 94),(R Z5724 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6480,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3824,Z7491,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4415 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R (R Z5287 u109 109) u115 115),Z1030,Z1030⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z298,(R (R Z4915 u84 84) u114 114),Z298,Z298⟩,⟨Z1194,Z5420,Z1194,Z1194⟩,⟨(R u71 Z2022 71),Z6116,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3443,Z6906,Z3443,Z3443⟩⟩,⟨⟨Z476,(R Z5057 u84 84),Z476,Z476⟩,⟨Z1384,(R Z5566 u114 114),Z1384,Z1384⟩,⟨Z2230,Z6364,Z2230,Z2230⟩,⟨Z3649,Z7133,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5170 u84 84) u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z5759 u124 124),Z1590,Z1590⟩,⟨(R u57 Z2521 57),Z6520,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3875,Z7525,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4581 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5312 u124 124) u127 127),Z1076,Z1076⟩,⟨Z1893,Z5982,Z1893,Z1893⟩,⟨(R u126 Z3197 126),Z6767,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4946 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6154,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3503,Z6949,Z3503,Z3503⟩⟩,⟨⟨Z519,(R Z5078 u84 84),Z519,Z519⟩,⟨(R u12 Z1402 12),Z5608,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2252 12),Z6400,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3712,Z7215,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z847 65),Z5194,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5785 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6558,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4136 u84 84),Z7587,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4646 u109 109) u127 127),Z141,Z141⟩,⟨Z1118,(R Z5346 u114 114),Z1118,Z1118⟩,⟨(R (R Z1949 u46 46) u54 54),Z6016,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3319,Z6818,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5003,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5498 u114 114) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6202,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3550,Z6993,Z3550,Z3550⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R Z5107 u84 84) u109 109),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5639 u114 114) u117 117),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z5227 u109 109),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1734 u36 36),(R (R Z5806 u114 114) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6604,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4246 u124 124),Z7661,(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4363 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5270,Z976,Z976⟩,⟨(R u100 Z1846 100),(R (R Z5842 u114 114) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R (R Z4716 u117 117) u124 124),Z269,Z269⟩,⟨(R u71 Z1163 71),(R (R Z5395 u109 109) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z6891,Z3384,Z3384⟩⟩,⟨⟨Z436,(R Z5040 u124 124),Z436,Z436⟩,⟨Z1359,(R Z5545 u114 114),Z1359,Z1359⟩,⟨Z2206,Z6272,Z2206,Z2206⟩,⟨Z3609,Z7082,Z3609,Z3609⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5152 u84 84) u115 115),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R Z5736 u124 124),Z1557,Z1557⟩,⟨(R u64 Z2460 64),Z6496,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3837,Z7497,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,(R Z4462 u124 124),Z35,Z35⟩,⟨Z1046,(R Z5292 u114 114),Z1046,Z1046⟩,⟨(R u100 Z1862 100),Z5954,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4921,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),(R Z5429 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6124,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨Z486,(R Z5062 u84 84),Z486,Z486⟩,⟨Z1390,(R (R Z5576 u114 114) u127 127),Z1390,Z1390⟩,⟨Z2236,Z6372,Z2236,Z2236⟩,⟨Z3670,Z7169,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5176 u84 84) u124 124),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5766 u109 109) u124 124),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6532,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R Z3966 u124 124),Z7543,(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4586 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5323 u117 117),Z1088,Z1088⟩,⟨Z1898,Z5990,Z1898,Z1898⟩,⟨(R u64 Z3220 64),Z6795,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4951 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1254 57),(R Z5475 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2074 100),Z6172,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3512,Z6955,Z3512,Z3512⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5086 u84 84) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5616 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2261 12),Z6408,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3718,Z7234,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z854 65),(R Z5200 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5791 u109 109) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6570,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z4171 u84 84) u115 115),Z7591,(R (R Z4171 u84 84) u115 115),(R (R Z4171 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4666 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5371 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z370 71),Z5012,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5505 u117 117) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨Z3566,Z7005,Z3566,Z3566⟩⟩,⟨⟨Z609,(R (R Z5113 u84 84) u124 124),Z609,Z609⟩,⟨Z1447,(R (R Z5645 u115 115) u124 124),Z1447,Z1447⟩,⟨Z2413,Z6440,Z2413,Z2413⟩,⟨Z3782,Z7309,Z3782,Z3782⟩⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5234 u127 127),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1743,(R (R Z5813 u117 117) u127 127),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6612,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R Z4252 u127 127),Z7701,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4307 u124 124),Z7751,(R u1 Z5 1)⟩,⟨Z942,(R Z5241 u114 114),Z942,Z942⟩,⟨Z1765,(R (R Z5822 u109 109) u127 127),Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4687 u114 114) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5376 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),Z6046,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3351,Z6847,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),(R Z5020 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1336 u94 94),(R Z5516 u115 115),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,⟨Z3574,Z7027,Z3574,Z3574⟩⟩,⟨⟨Z621,(R (R Z5121 u84 84) u114 114),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5711 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,Z6456,Z2425,Z2425⟩,⟨Z3801,Z7322,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4390 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z987,(R Z5277 u109 109),Z987,Z987⟩,⟨(R u100 Z1851 100),(R (R Z5849 u117 117) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R (R Z4731 u124 124) u127 127),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5406 u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6092,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3415,Z6896,Z3415,Z3415⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5046 u114 114) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1370,(R Z5557 u124 124),Z1370,Z1370⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z3632,Z7090,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z689 80),(R Z5158 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1574,(R (R Z5746 u115 115) u127 127),Z1574,Z1574⟩,⟨(R u80 Z2489 80),Z6506,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3858,Z7508,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4468 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5301 u114 114) u124 124),Z1054,Z1054⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R u57 Z3033 57),Z6751,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4929 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z5439 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6134,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨Z491,(R (R Z5068 u84 84) u115 115),Z491,Z491⟩,⟨Z1395,(R (R Z5583 u117 117) u127 127),Z1395,Z1395⟩,⟨Z2241,Z6382,Z2241,Z2241⟩,⟨Z3690,Z7202,Z3690,Z3690⟩⟩,⟨⟨Z811,(R (R (R Z5182 u84 84) u114 114) u127 127),Z811,Z811⟩,⟨Z1637,(R (R Z5775 u114 114) u117 117),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6542,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4118 u127 127),Z7557,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5338 u124 124),Z1103,Z1103⟩,⟨(R (R Z1923 u109 109) u117 117),Z6002,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6806,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4977 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R Z5486 u109 109) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3524,Z6967,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z554 12),(R Z5093 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1411 12),(R (R Z5628 u109 109) u117 117),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6418,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3738,Z7258,Z3738,Z3738⟩⟩,⟨⟨Z877,(R Z5214 u109 109),Z877,Z877⟩,⟨(R u65 Z1703 65),(R Z5797 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,Z6582,Z2839,Z2839⟩,⟨(R (R Z4186 u84 84) u127 127),Z7601,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4313,Z7765,(R u1 Z12 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5246 u127 127),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1789 u36 36),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6642,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4692 u114 114) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5381 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨Z3359,Z6880,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R Z5027 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z5533,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2187 u110 110),Z6248,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3591,Z7041,Z3591,Z3591⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5139 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1495 u94 94),Z5718,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6472,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3808,Z7366,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4407 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5283 u124 124),Z1025,Z1025⟩,⟨(R u100 Z1855 100),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,(R Z4906 u84 84),Z295,Z295⟩,⟨Z1182,(R (R Z5413 u117 117) u124 124),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6106,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3428,Z6901,Z3428,Z3428⟩⟩,⟨⟨Z465,(R (R Z5052 u117 117) u124 124),Z465,Z465⟩,⟨Z1376,(R (R Z5562 u109 109) u117 117),Z1376,Z1376⟩,⟨Z2225,Z6358,Z2225,Z2225⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5165 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5753 u109 109),Z1580,Z1580⟩,⟨(R u57 Z2509 57),Z6514,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3864,Z7517,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4552 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R (R Z5306 u115 115) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1883,Z5976,Z1883,Z1883⟩,⟨(R u64 Z3090 64),Z6758,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4939,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5463 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6148,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3498,Z6926,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z499 12),(R Z5073 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1399,(R Z5604 u117 117),Z1399,Z1399⟩,⟨(R u12 Z2246 12),Z6390,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3707,Z7207,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5781 u115 115) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2735,Z6552,Z2735,Z2735⟩,⟨(R Z4124 u84 84),Z7578,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4643 u109 109) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,Z5343,Z1112,Z1112⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6812,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4985 u114 114),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5493 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6196,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3545,Z6983,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5101 u84 84) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1421,(R Z5634 u117 117),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),Z6426,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3756,Z7266,Z3756,Z3756⟩⟩,⟨⟨Z895,(R Z5221 u127 127),Z895,Z895⟩,⟨Z1720,(R (R Z5802 u114 114) u115 115),Z1720,Z1720⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),Z6592,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,⟨Z4197,Z7646,Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4355 u117 117),Z7793,(R u1 Z16 1)⟩,⟨Z972,(R Z5267 u127 127),Z972,Z972⟩,⟨(R u100 Z1796 100),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2952 121),Z6658,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z266,(R (R Z4707 u115 115) u127 127),Z266,Z266⟩,⟨(R u7 Z1149 7),(R Z5388 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6064,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5034 u109 109) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z5540 u124 124),Z1349,Z1349⟩,⟨Z2196,Z6260,Z2196,Z2196⟩,⟨Z3596,Z7049,Z3596,Z3596⟩⟩,⟨⟨Z652,(R (R Z5147 u84 84) u127 127),Z652,Z652⟩,⟨Z1499,(R (R Z5730 u109 109) u124 124),Z1499,Z1499⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6484,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3830,Z7492,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4416 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5288 u109 109) u117 117),Z1032,Z1032⟩,⟨(R u100 Z1859 100),(R (R (R Z5865 u115 115) u117 117) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z3019 57),Z6720,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4917 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R Z5423 u109 109),Z1196,Z1196⟩,⟨(R u71 Z2023 71),Z6118,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3445,Z6907,Z3445,Z3445⟩⟩,⟨⟨Z483,(R Z5058 u84 84),Z483,Z483⟩,⟨Z1386,(R Z5570 u124 124),Z1386,Z1386⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨Z3651,Z7141,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1600 u79 79),(R Z5760 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u57 Z2522 57),Z6522,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3880,Z7526,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4582 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5314,Z1077,Z1077⟩,⟨Z1894,Z5984,Z1894,Z1894⟩,⟨(R u126 Z3204 126),Z6769,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4947 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5471 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2070 120),Z6158,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3505,Z6950,Z3505,Z3505⟩⟩,⟨⟨Z535,(R Z5079 u84 84),Z535,Z535⟩,⟨Z1403,Z5610,Z1403,Z1403⟩,⟨Z2254,Z6402,Z2254,Z2254⟩,⟨Z3713,Z7217,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z849 65),Z5195,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5788 u124 124) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6560,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7588,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4648 u109 109) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1121,(R Z5348 u117 117),Z1121,Z1121⟩,⟨(R (R Z1950 u46 46) u54 54),Z6018,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3320,Z6819,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z5008 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5501 u115 115) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2131 u109 109),Z6208,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3551,Z6995,Z3551,Z3551⟩⟩,⟨⟨Z599,(R Z5108 u84 84),Z599,Z599⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5641 u114 114) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2402,Z6434,Z2402,Z2402⟩,⟨Z3776,Z7287,Z3776,Z3776⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5228,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1735 u36 36),(R (R Z5809 u115 115) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6606,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4247 u124 124),Z7691,(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z5271 u114 114),Z978,Z978⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5843 u115 115) u117 117),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2956 121),Z6674,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R (R Z4718 u117 117) u127 127),Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5396 u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z5041 u127 127),Z440,Z440⟩,⟨Z1363,(R Z5549 u124 124),Z1363,Z1363⟩,⟨Z2207,Z6276,Z2207,Z2207⟩,⟨Z3610,Z7083,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5153 u84 84) u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1560,(R Z5737 u127 127),Z1560,Z1560⟩,⟨(R u64 Z2462 64),Z6498,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3839,Z7498,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4463 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R Z5293 u115 115),Z1047,Z1047⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5956,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z3029 57),Z6738,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4923,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1206 u56 56),(R Z5430 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2052 u36 36),Z6126,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3451,Z6912,Z3451,Z3451⟩⟩,⟨⟨(R Z487 u76 76),(R Z5063 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1391,(R (R Z5577 u115 115) u117 117),Z1391,Z1391⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,⟨Z3674,Z7174,Z3674,Z3674⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z5177 u84 84) u127 127),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5767 u109 109) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6534,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R Z4052 u84 84),Z7545,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4603 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5325 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1919 u109 109),Z5992,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u64 Z3221 64),Z6796,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z334,(R Z4964 u124 124),Z334,Z334⟩,⟨(R u121 Z1265 121),(R Z5477 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6178,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3517,Z6956,Z3517,Z3517⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5087 u84 84) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1407,(R Z5623 u124 124),Z1407,Z1407⟩,⟨Z2269,Z6410,Z2269,Z2269⟩,⟨Z3719,Z7239,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),Z5201,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R (R Z5792 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z6572,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7592,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z194,(R Z4667 u124 124),Z194,Z194⟩,⟨(R Z1127 u94 94),(R Z5372 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨Z3326,Z6835,Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z5015 u114 114),Z387,Z387⟩,⟨Z1316,(R (R Z5508 u124 124) u127 127),Z1316,Z1316⟩,⟨(R (R Z2157 u46 46) u58 58),Z6216,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3568,Z7017,Z3568,Z3568⟩⟩,⟨⟨Z612,(R (R Z5114 u84 84) u127 127),Z612,Z612⟩,⟨Z1458,(R (R Z5646 u115 115) u127 127),Z1458,Z1458⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,⟨Z3783,Z7310,Z3783,Z3783⟩⟩,⟨⟨Z917,Z5236,Z917,Z917⟩,⟨(R u100 Z1749 100),(R (R Z5816 u124 124) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6614,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4261,Z7714,Z4261,Z4261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u124 124),Z7754,(R u1 Z6 1)⟩,⟨Z943,(R Z5242 u115 115),Z943,Z943⟩,⟨Z1779,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1779,Z1779⟩,⟨(R u57 Z2945 57),Z6634,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4688 u114 114) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5377 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z6048,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3352,Z6852,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R Z5021 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1337 u94 94),(R Z5517 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2177,Z6232,Z2177,Z2177⟩,⟨Z3575,Z7033,Z3575,Z3575⟩⟩,⟨⟨Z623,(R (R Z5123 u84 84) u117 117),Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5715 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2426,Z6460,Z2426,Z2426⟩,⟨Z3803,Z7332,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u52 52),Z5278,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5852 u124 124) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2961 121),Z6690,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R (R Z4732 u124 124) u127 127),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5407 u114 114) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6100,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3424,Z6897,Z3424,Z3424⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5047 u115 115) u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1372,(R Z5558 u127 127),Z1372,Z1372⟩,⟨Z2222,Z6352,Z2222,Z2222⟩,⟨Z3633,Z7094,Z3633,Z3633⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5161 u84 84) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1577,(R (R Z5748 u117 117) u124 124),Z1577,Z1577⟩,⟨(R u80 Z2498 80),Z6508,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3859,Z7512,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4546 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5302 u114 114) u127 127),Z1060,Z1060⟩,⟨Z1876,Z5966,Z1876,Z1876⟩,⟨(R u57 Z3034 57),Z6752,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4931 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),(R Z5441 u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u100 Z2057 100),Z6136,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5069 u84 84) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1396,(R (R Z5586 u124 124) u127 127),Z1396,Z1396⟩,⟨Z2242,Z6384,Z2242,Z2242⟩,⟨Z3691,Z7203,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5183 u84 84) u115 115) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1638 80),(R (R Z5777 u114 114) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2635 u52 52),Z6544,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4120 u127 127),Z7560,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4630 u109 109) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5339 u127 127),Z1105,Z1105⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6807,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4978 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5487 u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z6190,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3528,Z6972,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z555 12),(R Z5095 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1412,(R (R Z5630 u109 109) u124 124),Z1412,Z1412⟩,⟨Z2308,Z6420,Z2308,Z2308⟩,⟨Z3739,Z7260,Z3739,Z3739⟩⟩,⟨⟨Z879,Z5215,Z879,Z879⟩,⟨(R u65 Z1704 65),(R Z5798 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6584,Z2842,Z2842⟩,⟨(R (R Z4187 u84 84) u127 127),Z7633,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4316,Z7778,(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5260 u109 109),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1790 u36 36),(R (R (R Z5831 u109 109) u115 115) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2949 121),Z6644,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,(R (R Z4702 u115 115) u124 124),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5382 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z422 65),(R Z5028 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5534 u109 109),Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z6252,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3593,Z7043,Z3593,Z3593⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5141 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1496 u94 94),(R Z5719 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6476,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3809,Z7489,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5284 u127 127),Z1027,Z1027⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,(R Z4911 u84 84),Z296,Z296⟩,⟨Z1183,(R (R Z5414 u117 117) u127 127),Z1183,Z1183⟩,⟨(R u71 Z2019 71),Z6108,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩,⟨⟨Z472,(R (R Z5053 u117 117) u127 127),Z472,Z472⟩,⟨Z1379,(R (R Z5564 u109 109) u124 124),Z1379,Z1379⟩,⟨Z2226,Z6360,Z2226,Z2226⟩,⟨Z3645,Z7130,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5167 u84 84) u109 109) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z5754,Z1581,Z1581⟩,⟨(R u57 Z2512 57),Z6516,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4554,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R Z5308 u117 117) u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨(R (R Z3095 u52 52) u58 58),Z6760,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z4941,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5464,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2064 120),Z6150,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3500,Z6929,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z500 12),(R Z5075 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1400 12),(R Z5606 u124 124),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2248,Z6392,Z2248,Z2248⟩,⟨Z3708,Z7211,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5782 u115 115) u127 127),Z1659,Z1659⟩,⟨Z2738,Z6554,Z2738,Z2738⟩,⟨(R Z4131 u84 84),Z7582,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4644 u109 109) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5344 u109 109),Z1114,Z1114⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨Z3317,Z6814,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R Z4989 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R (R Z5495 u114 114) u117 117),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6198,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3546,Z6987,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z562 12),(R Z5102 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5636 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6428,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3757,Z7267,Z3757,Z3757⟩⟩,⟨⟨Z907,Z5224,Z907,Z907⟩,⟨Z1729,(R (R Z5803 u114 114) u117 117),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6600,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z4200,Z7647,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4356 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5268,Z973,Z973⟩,⟨(R Z1817 u115 115),(R (R Z5839 u114 114) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,(R (R Z4714 u117 117) u124 124),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5389 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5035 u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z5541 u127 127),Z1352,Z1352⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨Z3606,Z7052,Z3606,Z3606⟩⟩,⟨⟨Z657,(R Z5148 u84 84),Z657,Z657⟩,⟨Z1553,(R (R Z5731 u109 109) u127 127),Z1553,Z1553⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3833,Z7493,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4418 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5290 u109 109) u124 124),Z1038,Z1038⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z3020 57),Z6721,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4919 u84 84) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,(R Z5426 u115 115),Z1199,Z1199⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨Z3446,Z6908,Z3446,Z3446⟩⟩,⟨⟨Z484,(R Z5059 u84 84),Z484,Z484⟩,⟨Z1388,(R Z5571 u127 127),Z1388,Z1388⟩,⟨Z2233,Z6368,Z2233,Z2233⟩,⟨Z3663,Z7158,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5172 u84 84) u114 114),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5761 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6524,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3881,Z7527,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4583 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨Z1895,Z5986,Z1895,Z1895⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6793,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4948 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5472 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2072 120),Z6160,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3506,Z6951,Z3506,Z3506⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5081 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u12 Z1404 12),(R Z5611 u114 114),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2255 12),Z6404,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3715,Z7223,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5789 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6566,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4164 u84 84),Z7589,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4652 u114 114),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1123 u94 94),(R Z5350 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨Z3321,Z6825,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5010 u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1312 u58 58),(R (R Z5502 u115 115) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨Z3563,Z6996,Z3563,Z3563⟩⟩,⟨⟨Z602,(R (R Z5110 u84 84) u115 115),Z602,Z602⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5642 u114 114) u127 127),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2404,Z6436,Z2404,Z2404⟩,⟨Z3778,Z7289,Z3778,Z3778⟩⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5231 u117 117),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z1739 100),(R (R Z5810 u115 115) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u120 Z2914 120),Z6608,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4248 u124 124),Z7693,(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4366 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R Z5272 u115 115),Z981,Z981⟩,⟨(R u100 Z1848 100),(R (R Z5845 u115 115) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2957 121),Z6676,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z271,(R (R Z4719 u117 117) u127 127),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z5397 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z5042 u114 114) u115 115),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1364,(R Z5550 u127 127),Z1364,Z1364⟩,⟨Z2212,Z6280,Z2212,Z2212⟩,⟨Z3611,Z7085,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5155 u84 84) u124 124),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1566,(R (R Z5741 u114 114) u124 124),Z1566,Z1566⟩,⟨(R u64 Z2471 64),Z6500,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3840,Z7501,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4464 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5296 u124 124),Z1049,Z1049⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5958,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z3030 57),Z6739,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4926,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1207 u56 56),Z5432,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6128,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3452,Z6914,Z3452,Z3452⟩⟩,⟨⟨(R Z488 u76 76),(R Z5064 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1392,(R (R Z5579 u115 115) u124 124),Z1392,Z1392⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,⟨Z3675,Z7176,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R (R Z5178 u84 84) u114 114) u115 115),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1606,(R Z5768 u114 114),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6536,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4060,Z7547,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4614 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1920 u117 117),Z5994,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3231,Z6797,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R Z4965 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z5479 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2076 120),Z6180,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3519,Z6958,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z548 12),(R Z5088 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1408 12),(R Z5624 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u100 Z2270 100),Z6412,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3733,Z7248,Z3733,Z3733⟩⟩,⟨⟨Z864,(R Z5206 u124 124),Z864,Z864⟩,⟨(R u65 Z1698 65),(R (R Z5794 u109 109) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z6574,Z2825,Z2825⟩,⟨(R (R Z4182 u84 84) u124 124),Z7593,(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5373,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,Z6032,Z1963,Z1963⟩,⟨Z3328,Z6838,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z5016 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z5510,Z1317,Z1317⟩,⟨(R (R Z2159 u46 46) u58 58),Z6218,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3569,Z7018,Z3569,Z3569⟩⟩,⟨⟨Z615,(R Z5116 u84 84),Z615,Z615⟩,⟨Z1459,(R (R Z5648 u117 117) u124 124),Z1459,Z1459⟩,⟨Z2417,Z6450,Z2417,Z2417⟩,⟨Z3784,Z7311,Z3784,Z3784⟩⟩,⟨⟨Z926,Z5237,Z926,Z926⟩,⟨(R u100 Z1751 100),(R (R Z5817 u109 109) u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6618,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z4276,Z7729,Z4276,Z4276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4310 u127 127),Z7755,(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5243 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1787 u36 36),(R (R (R Z5827 u109 109) u114 114) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2946 57),Z6636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4690 u114 114) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5378 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6052,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z5023 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5519 u124 124),Z1338,Z1338⟩,⟨(R Z2183 u110 110),Z6240,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3579,Z7039,Z3579,Z3579⟩⟩,⟨⟨Z625,(R (R Z5125 u84 84) u124 124),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5716 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,Z6464,Z2427,Z2427⟩,⟨Z3805,Z7334,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4402 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z994 u52 52),(R Z5279 u114 114),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u100 Z1853 100),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2962 121),Z6698,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4904 u84 84),Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5410 u115 115) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5049 u115 115) u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1373,(R Z5559 u109 109),Z1373,Z1373⟩,⟨Z2223,Z6354,Z2223,Z2223⟩,⟨Z3635,Z7097,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5163 u84 84) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R (R Z5749 u117 117) u127 127),Z1578,Z1578⟩,⟨(R (R Z2501 u110 110) u128 128),Z6510,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3861,Z7513,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4548 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R Z5303 u115 115) u117 117),Z1070,Z1070⟩,⟨Z1877,Z5968,Z1877,Z1877⟩,⟨(R u121 Z3060 121),Z6754,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4935 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R Z5442 u127 127),Z1222,Z1222⟩,⟨(R u120 Z2059 120),Z6138,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3488,Z6922,Z3488,Z3488⟩⟩,⟨⟨Z493,(R (R Z5071 u84 84) u124 124),Z493,Z493⟩,⟨(R u12 Z1397 12),(R Z5600 u109 109),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨Z3694,Z7204,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1640 80),(R (R Z5778 u114 114) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),Z6548,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4121 u84 84),Z7567,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5341,Z1108,Z1108⟩,⟨Z1925,Z6006,Z1925,Z1925⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6808,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4981,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5490 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5096 u84 84) u114 114),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1413 12),(R (R Z5631 u109 109) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2310,Z6422,Z2310,Z2310⟩,⟨Z3754,Z7261,Z3754,Z3754⟩⟩,⟨⟨Z882,(R Z5218 u117 117),Z882,Z882⟩,⟨Z1706,(R Z5800 u124 124),Z1706,Z1706⟩,⟨(R Z2848 u56 56),Z6586,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7639,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4344,Z7779,(R u1 Z14 1)⟩,⟨(R Z969 u115 115),(R Z5262 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1791,(R (R (R Z5833 u109 109) u117 117) u124 124),Z1791,Z1791⟩,⟨(R u121 Z2950 121),Z6652,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z259,(R (R Z4704 u115 115) u124 124),Z259,Z259⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6060,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5030 u109 109) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z5537 u115 115),Z1346,Z1346⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨Z3594,Z7044,Z3594,Z3594⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5144 u84 84) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1497 u94 94),(R Z5723 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6478,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3823,Z7490,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4414 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R (R Z5286 u109 109) u114 114),Z1028,Z1028⟩,⟨(R u100 Z1857 100),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6717,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z297,(R Z4912 u84 84),Z297,Z297⟩,⟨Z1193,(R (R Z5417 u124 124) u127 127),Z1193,Z1193⟩,⟨(R u71 Z2021 71),Z6114,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3439,Z6905,Z3439,Z3439⟩⟩,⟨⟨Z473,(R (R Z5056 u124 124) u127 127),Z473,Z473⟩,⟨Z1381,(R (R Z5565 u109 109) u127 127),Z1381,Z1381⟩,⟨Z2228,Z6362,Z2228,Z2228⟩,⟨Z3647,Z7132,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,(R Z5755 u114 114),Z1584,Z1584⟩,⟨(R u57 Z2518 57),Z6518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3868,Z7523,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R (R Z5309 u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6763,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4942,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5468 u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2067 100),Z6152,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z503 12),(R Z5077 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1401,(R Z5607 u127 127),Z1401,Z1401⟩,⟨(R u12 Z2249 12),Z6398,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3710,Z7212,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5784 u117 117) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6556,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4132 u84 84),Z7584,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4645 u109 109) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,Z5345,Z1115,Z1115⟩,⟨(R (R Z1945 u46 46) u54 54),Z6014,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3318,Z6817,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),(R Z4990 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1302,(R (R Z5497 u114 114) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6200,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3547,Z6988,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z566 12),(R Z5106 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5637 u127 127),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6430,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩,⟨⟨(R Z911 u84 84),Z5226,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1732,(R (R Z5805 u114 114) u124 124),Z1732,Z1732⟩,⟨(R u120 Z2908 120),Z6602,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4240 u117 117),Z7648,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4362 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,(R Z5269 u109 109),Z975,Z975⟩,⟨(R u100 Z1845 100),(R (R Z5841 u114 114) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R (R Z4715 u117 117) u124 124),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5390 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6070,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R Z5036 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5543 u109 109),Z1358,Z1358⟩,⟨Z2200,Z6268,Z2200,Z2200⟩,⟨Z3608,Z7054,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5150 u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1554,(R Z5732 u114 114),Z1554,Z1554⟩,⟨Z2459,Z6494,Z2459,Z2459⟩,⟨Z3835,Z7495,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4420 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5291 u109 109) u127 127),Z1044,Z1044⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z3021 57),Z6727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4920 u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,(R Z5427 u117 117),Z1203,Z1203⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨Z3447,Z6909,Z3447,Z3447⟩⟩,⟨⟨Z485,(R Z5060 u84 84),Z485,Z485⟩,⟨Z1389,(R (R Z5575 u114 114) u124 124),Z1389,Z1389⟩,⟨Z2234,Z6370,Z2234,Z2234⟩,⟨Z3666,Z7159,Z3666,Z3666⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5174 u84 84) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5762 u109 109) u114 114),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6530,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3883,Z7541,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4584 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5318,Z1082,Z1082⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨(R u64 Z3219 64),Z6794,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4950 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6168,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3509,Z6954,Z3509,Z3509⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5082 u84 84) u114 114),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1405,(R Z5615 u124 124),Z1405,Z1405⟩,⟨(R u12 Z2258 12),Z6406,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3716,Z7227,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R (R Z5790 u109 109) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6568,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R (R Z4168 u84 84) u114 114),Z7590,(R (R Z4168 u84 84) u114 114),(R (R Z4168 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4660 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1124 u94 94),(R Z5351 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨Z3322,Z6829,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5011 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5504 u117 117) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2138,Z6212,Z2138,Z2138⟩,⟨Z3564,Z6997,Z3564,Z3564⟩⟩,⟨⟨Z606,(R (R Z5111 u84 84) u117 117),Z606,Z606⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5643 u115 115) u117 117),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2407,Z6438,Z2407,Z2407⟩,⟨Z3780,Z7308,Z3780,Z3780⟩⟩,⟨⟨(R Z915 u114 114),(R Z5233 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1740 100),(R (R Z5812 u117 117) u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6610,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4250 u127 127),Z7696,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4368 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5275 u124 124),Z982,Z982⟩,⟨(R u100 Z1849 100),(R (R Z5846 u115 115) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2958 121),Z6678,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,(R (R Z4720 u117 117) u127 127),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5401 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z6894,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z451 12),(R (R Z5043 u114 114) u117 117),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1365,(R Z5551 u109 109),Z1365,Z1365⟩,⟨Z2217,Z6284,Z2217,Z2217⟩,⟨Z3613,Z7087,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5156 u84 84) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1568,(R (R Z5742 u114 114) u127 127),Z1568,Z1568⟩,⟨Z2485,Z6502,Z2485,Z2485⟩,⟨Z3841,Z7502,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4466 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,(R Z5297 u127 127),Z1050,Z1050⟩,⟨(R u100 Z1866 100),Z5960,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z3031 57),Z6744,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4927,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1208 u56 56),(R Z5435 u109 109),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2054 u56 56),Z6130,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5065 u84 84) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1393,(R (R Z5580 u115 115) u127 127),Z1393,Z1393⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨Z3677,Z7178,Z3677,Z3677⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1611,(R Z5772 u124 124),Z1611,Z1611⟩,⟨Z2629,Z6538,Z2629,Z2629⟩,⟨Z4084,Z7551,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4618 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5330,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5996,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z3237 u61 61),Z6800,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4968,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5480 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z3521,Z6961,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z549 12),(R Z5089 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1409,(R (R Z5626 u109 109) u114 114),Z1409,Z1409⟩,⟨(R u100 Z2273 100),Z6414,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3735,Z7251,Z3735,Z3735⟩⟩,⟨⟨Z868,(R Z5207 u127 127),Z868,Z868⟩,⟨(R u65 Z1700 65),(R (R Z5795 u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,Z6576,Z2836,Z2836⟩,⟨(R (R Z4183 u84 84) u124 124),Z7594,(R (R Z4183 u84 84) u124 124),(R (R Z4183 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5374 u109 109),Z1129,Z1129⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨Z3339,Z6842,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z5017 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5513 u109 109),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6220,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3570,Z7023,Z3570,Z3570⟩⟩,⟨⟨Z618,(R Z5117 u84 84),Z618,Z618⟩,⟨Z1461,(R (R Z5649 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2418,Z6452,Z2418,Z2418⟩,⟨Z3786,Z7316,Z3786,Z3786⟩⟩,⟨⟨Z938,(R Z5239 u109 109),Z938,Z938⟩,⟨(R u100 Z1753 100),(R (R Z5818 u109 109) u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2939 57),Z6620,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4288,Z7742,Z4288,Z4288⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42690 ok42690)
