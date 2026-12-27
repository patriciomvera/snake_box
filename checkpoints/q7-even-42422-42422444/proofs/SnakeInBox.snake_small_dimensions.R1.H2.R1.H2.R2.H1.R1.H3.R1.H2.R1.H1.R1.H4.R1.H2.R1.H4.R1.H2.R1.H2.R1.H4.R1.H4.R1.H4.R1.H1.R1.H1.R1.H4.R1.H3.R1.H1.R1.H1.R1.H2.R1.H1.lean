import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 136347495432220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369543875) (lf 1080983771698561114) (lf 15369543875) (lf 15369543875)) (node (lf 135255904018598) (lf 855766398478565398) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 614411) (lf 1035911486239457304) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 1026915279751872556) (lf 11208532105) (lf 11208532105)) (node (lf 8117504253868195217548) (lf 1103475376589717516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138960) (lf 855775193363628070) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403111059) (lf 774702701744455704) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 8634085131775761973300) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 134702925660222) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 130849266532440) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929289) (lf 1080981568514555928) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 1026940568519524416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 6272559594774731063308) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326241))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 119861129461788) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558381068294) (lf 8412724223781565628506) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 126450682527755) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 134700107235348) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 104465953243198) (lf 974947) (lf 974947))) (node (node (lf 99516071190661) (lf 7822194189957278826520) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 117659958509622) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865689) (lf 134705073340504) (lf 66526426865689) (lf 66526426865689)) (lf 3227907)) (node (node (lf 10404368998033136959498) (lf 9150666008041444212760) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142506) (lf 1053968763756265536) (lf 12752142506) (lf 12752142506)) (node (lf 1153045214564942032) (lf 828753600296828940) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 1035953265466703900) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206509478091) (lf 9150621013826612281444) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 7674701306558673305632) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 123154362794048) (lf 1695919) (lf 1695919)) (node (lf 3020251149) (lf 954862082686713908) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 134702523777060) (lf 16174948559) (lf 16174948559)) (node (lf 1108019663920054450) (lf 122058139484248) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632915856606773254) (lf 819738699360550936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 9150566945342316298294) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 675614717875765256) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 2214846491) (lf 819754091852234780) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 8486529206778466173004) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 675621314945531924) (lf 15504007331) (lf 15504007331)) (lf 3227973))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 7822230229749414133804) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1103469878763061256) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 828759099465662500) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 126458199597158) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8634031088580233429044) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 134702523875376) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8191291225207982391364) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 8412634115505134338072) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 117661971939392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 936849886690279432) (lf 69825498701903) (lf 69825498701903)) (lf 3211543)) (node (node (lf 14966579355) (lf 1008906378532012060) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1008922873220038740) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 828750302432985110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1035940071326973980) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369609413) (lf 1080987070233444448) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 82470352125974) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 83571944439832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1116987273641459756) (lf 12416589989) (lf 12416589989)) (node (lf 8707854109071898083468) (lf 1103492968776024076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 936839987327451174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161240211) (lf 918817891967795224) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8486529193584326639668) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 134703328313412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753864851676)) (node (node (lf 101715631349909) (lf 8412724187497681911832) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 1117012562409111616) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 128657222615068) (lf 12013854883) (lf 12013854883)) (node (lf 1704132) (lf 8855473103149164445786) (lf 1704132) (lf 1704132)) (node (lf 1071986469458690250) (lf 828759099197227040) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 1008900883591462956) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 9150666019036560490540) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 1103489670912180246) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1071961177267748926) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 774702707247513624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 1035927976698970166) (lf 1466419) (lf 1466419)) (node (lf 1549304248956297240) (lf 134706147213416) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3449251)) (node (node (lf 14698111123) (lf 94562295316508) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 1080992560946430016) (lf 104465551409306) (lf 104465551409306)) (node (lf 1153045214564843680) (lf 882806691430170636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 125352782102556) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 9150666049822886068324) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 882793493800976416) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 126450682822667) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 1026919677798383668) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353741) (lf 134701181108260) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 1071978769453793374) (lf 2007221) (lf 2007221))) (node (node (lf 118208171548823) (lf 9150404799263056248856) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 8855464076158700388406) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253801626) (lf 720650713075810312) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326221)) (node (node (lf 2080595991) (lf 117659824193564) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 1008923978503028820) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 7010483405318030360596) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 8486313016404165951532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 134702523547656) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411994799) (lf 1071946878650351652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 14362329099) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 981902378591273012) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1103503966308384816) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 999910174259494982) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233367) (lf 8265096191712208519192) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 1053958868151468096) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 855758701897170952) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326231)) (node (node (lf 8191210140627843104918) (lf 1080963973643681820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1026937271729553492) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 720658410730946582) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 123156108132496) (lf 117661971939356) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369543813) (lf 1117018066275729508) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 792718203792261146) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 4295196679) (lf 112709673787525) (lf 112709673787525)) (node (lf 828759099600830600) (lf 8486457131592242069548) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 1103473178103300116) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 999890383050309670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190542357) (lf 1008889885857382424) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 8855473082258443518004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145746) (lf 134704133701702) (lf 135254830145746) (lf 135254830145746)) (lf 1720444884563509310)) (node (node (lf 720660063086346376) (lf 9150593950447406153752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622745) (lf 1080987063388209216) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 666609716570521612) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1053962166686400540) (lf 1351717) (lf 1351717)) (node (lf 1704072) (lf 9150612004428334268512) (lf 1704072) (lf 1704072)) (node (lf 1071985919098699946) (lf 8781442900588476366880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 98960341893131) (lf 1302673) (lf 1302673)) (node (lf 15771984035) (lf 7822239241346715402292) (lf 15771984035) (lf 15771984035)) (node (lf 62128917192781) (lf 134702523695130) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 122058139484230) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 963869286504759320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482931) (lf 100064014368822) (lf 1482931) (lf 1482931)) (node (lf 1558297154224275482) (lf 828743704423596040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3383707)) (node (node (lf 2214830107) (lf 981879282806915100) (lf 2214830107) (lf 2214830107)) (node (lf 434221) (lf 136347898544192) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 999900281742016524) (lf 7181475939) (lf 7181475939)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 126452293746716) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 9150666050922397696102) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856897071) (lf 936836689329520672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 136348502523968) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1116991671687970868) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 1103492970520854566) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 909831585313407038) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1008889885857677336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296319140) (lf 9150666024534118629430) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 738665112659066888) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 6375596055) (lf 1035926877187244060) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 1080981572541087828) (lf 4362477601) (lf 4362477601)) (node (lf 13134550210374361710628) (lf 720657311219318804) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162443))) (node (node (node (lf 1122437) (lf 774702707851493400) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 810742499382820908) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849541) (lf 134699301928968) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080995317913600174) (lf 882806693175001126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1080981570393604148) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 134703329247300) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956299961) (lf 122052770775110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48929945329673) (lf 8855392002071987912728) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 119861129461824) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 936823496263729160) (lf 123710025162959) (lf 123710025162959)) (lf 3244315)) (node (node (lf 18143888220177) (lf 116553870213148) (lf 18143888220177) (lf 18143888220177)) (node (lf 55530505150469) (lf 1035944470984310868) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118798886) (lf 747680007421476886) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1053958868151468060) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 126458199523430) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 84669375381530) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112159850864772) (lf 14362402844) (lf 112159850864772) (lf 112159850864772)) (node (lf 101166882275464) (lf 117659287928876) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 1103489670777962516) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 828759099868315690) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83418980732527781374738436) (lf 1080947480969052184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 9150666023434607001652) (lf 11879702701) (lf 11879702701)) (node (lf 135254830145686) (lf 134706147213382) (lf 135254830145686) (lf 135254830145686)) (lf 17248952545)) (node (node (lf 828750302635262088) (lf 9150611964845915668504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819259563) (lf 1053967664244621376) (lf 12819259563) (lf 12819259563)) (node (lf 141302345490641) (lf 828747003226963980) (lf 141302345490641) (lf 141302345490641)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1053965465221333020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1035951068054077536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 101165807894560) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 8855256909476329340980) (lf 3288703019) (lf 3288703019)) (node (lf 14027448525) (lf 134700912541728) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 111063023157322) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 8633886957998994522136) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 1026938374999277622) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 828744803935240200) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 18143888187405) (lf 1053936877918584860) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 1008923977966157900) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 76972793987084) (lf 15369789635) (lf 15369789635)) (lf 3522881))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 1117024657037197340) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053962173398212802) (lf 1117021358905032810) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438291503) (lf 87967910264864) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219409) (lf 1080980467862077524) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 9150503893848021368884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 134701315325990) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 104460584681534) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 1080947480969347096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296204436) (lf 1035940071326974016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 7674638242969750470664) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 12819112095) (lf 98964502642716) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 936849887495585812) (lf 130307497435301) (lf 130307497435301)) (lf 3440973))) (node (node (node (lf 1253513) (lf 83571943931928) (lf 1253513) (lf 1253513)) (node (lf 127005875298467) (lf 954857684640202796) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 1103463281961631756) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 101166210547750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 125353386295396) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 8486484157588052852788) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 16443179096) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 114356189331536) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330573015638421438472) (lf 1008923974476496920) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135801968320663) (lf 128657222615104) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 5682263784414951669772) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178785)) (node (node (lf 53330676293661) (lf 125351036977180) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 1080980467258097748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135255904018658) (lf 936849887629803542) (lf 135255904018658) (lf 135255904018658)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 8456241180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 1117012568717590618) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 8191210135125922136086) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 1053925884748972056) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 1035922479140831276) (lf 12416589991) (lf 12416589991)) (node (lf 8707800064226900869260) (lf 1103478675124649996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138928) (lf 8191210143922015158310) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 810731499300290584) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8855446060660679245876) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364932) (lf 134702925807678) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007277) (lf 1071978764487688286) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349911) (lf 1117010365533585432) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 1035947767908483136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 6493920523659648335884) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 123159664394268) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850871302) (lf 8486511200076538052698) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385041) (lf 128649974218763) (lf 385041) (lf 385041)) (node (lf 10994736874783047434250) (lf 8855473077860397006892) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966989007) (lf 134700107366420) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 936853188446388286) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 963864888458182680) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 981884780365217846) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 16442523736) (lf 66526963769369) (lf 66526963769369)) (lf 3252619)) (node (node (lf 10671579283) (lf 1116976278928293912) (lf 10671579283) (lf 10671579283)) (node (lf 12752142490) (lf 1080990361923141696) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976714698912) (lf 828755799320117260) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 1053967664244621340) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1035953267077333092) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 855771896036704288) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837191354318982) (lf 123151745286155) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 117659824291892) (lf 3288703013) (lf 3288703013)) (node (lf 15101206733) (lf 134701180829732) (lf 15101206733) (lf 15101206733)) (node (lf 2040053) (lf 12348883032) (lf 2040053) (lf 2040053))) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 8412724203990356328502) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 828747002958528520) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 2214846487) (lf 98960341893148) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 1026932873683042380) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442819) (lf 828747003763834900) (lf 15772442819) (lf 15772442819)) (lf 3342661))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 8043591158634331406380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 1103472077786349576) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 101166076330020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 131955757736048) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 8855392017465150701620) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 134701986136112) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 999906875724726340) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 8486421091800106762264) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 1008922871206674496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 101164197281800) (lf 69825498701855) (lf 69825498701855)) (lf 3227927)) (node (node (lf 12819095703) (lf 1026920777309929500) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8486529211176512684116) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 7010483406417541988374) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 1053954470104891420) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758931077) (lf 1117015867252473952) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642341) (lf 828750302701420570) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 98959536390151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 94566456229932) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 134699570495500) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 999890383050162214) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 954846689523630104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 8855464075059188760628) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653250196) (lf 1103492972534120516) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69826438225983)) (node (node (lf 101715094446217) (lf 8486511163792654336024) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 1026943867054456896) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 666609715362562060) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 131955757547548) (lf 12013887651) (lf 12013887651)) (node (lf 13960249480) (lf 1117012562812010586) (lf 13960249480) (lf 13960249480)) (node (lf 1071986469458690218) (lf 7674638256163890004000) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 1116987274648551468) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 1080958477025542188) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 134700241453078) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 909834889216999492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954846693886673028) (lf 6715425574329711493144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421747) (lf 1053942375476887606) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 119857371898002) (lf 918828887084204060) (lf 119857371898002) (lf 119857371898002)) (node (lf 532533) (lf 1117021358502264896) (lf 532533) (lf 532533)) (node (lf 1153045214430625952) (lf 909828289194442764) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 1053968763756265500) (lf 15369347237) (lf 15369347237)) (node (lf 129206509461699) (lf 1080989263351119972) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 8191237162221244547104) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 128649974513675) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 1035926877187342388) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1103512761596231716) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 130854232637544) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 918817891968090136) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 9150611981338590085174) (lf 101716973740181) (lf 101716973740181)) (node (lf 990912328639266970) (lf 8191075019440519381000) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162383)) (node (node (lf 4228112411) (lf 981883680853491740) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 1026938377012543572) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789)) (lf 3260743))) (node (node (node (lf 1188963496369373188) (lf 3506559) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 88859811120685952352403462) (lf 8633886968994110799916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1103489669972656136) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 828755801064947750) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14027071633) (lf 1080983766396960858) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 1008923976355545140) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 134701986414640) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 114356189265990) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945346057) (lf 8412670144302153367576) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 1080980466318344256) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 8191210127429340741640) (lf 123710025195735) (lf 123710025195735)) (lf 3490073)) (node (node (lf 1318945) (lf 1116992771199516700) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 8634112170965712289876) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 738672808166719510) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 1008922871206674460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 125358687895652) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 101165405241370) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 9060220956) (lf 112711552868493) (lf 112711552868493)) (node (lf 101166882275492) (lf 9150539918246993887276) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 1103475377126588436) (lf 7449747535) (lf 7449747535)) (node (lf 141303419117745) (lf 91266445148198) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801155093) (lf 1026904284635299864) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 9150620987438333214772) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122060220809366) (lf 16442392646) (lf 122060220809366) (lf 122060220809366)) (lf 1720444884026638398)) (node (node (lf 828750302635278484) (lf 1008889887871205400) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 1117015860944044096) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457250336) (lf 8191020978444014092300) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3506539) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 1080983764853276700) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960249480) (lf 1026943868799320160) (lf 13960249480) (lf 13960249480)) (node (lf 16175177963) (lf 855785095008075808) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 117659824873524) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 8412535051706494795828) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396644407632502292496) (lf 134700510019610) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 12348883014) (lf 2007219) (lf 2007219))) (node (node (lf 954862087250813060) (lf 8264952076524132401176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170915) (lf 963886880704331830) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224209946) (lf 666607517547266056) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1008900880973791260) (lf 15944730714125) (lf 15944730714125)) (node (lf 434205) (lf 963886882180726860) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 101164465848332) (lf 7181492323) (lf 7181492323)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 1080992560946429980) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576194228418) (lf 1080990362862747750) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826572574767) (lf 936836690403262496) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 136347495432203) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 98964502741044) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 1103496269055787046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 936853182003937342) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782210711) (lf 1026904284635594776) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296319124) (lf 1116992771602710582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 828753600028393480) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 6375858207) (lf 1053941275965161500) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 1117010369560117332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 828753600833699860) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211))) (node (node (node (lf 10268844169) (lf 810731504870522904) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 819749694476828716) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1103503963624030216) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 101166210400294) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 123154363039840) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1117010367412633652) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 16443179078) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 1071978764487606342) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48930482233353) (lf 9150539907251877609496) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 123159664394304) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162911) (lf 74773770731528) (lf 123710025162911) (lf 123710025162911)) (lf 3277083)) (node (node (lf 35736342732825) (lf 14361821212) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 8855491114249139077204) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214755541699262988326) (lf 8191102048734865047574) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1080980466318344220) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1117024663345496176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 738678304516898848) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 918828891648401540) (lf 123154362794012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882259080) (lf 9150566939844758159404) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 134700107087892) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107209818288) (lf 93465468403754) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516071190675) (lf 1116976278524887064) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 1080962875072053300) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 1103503968053215306) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303889133792)) (node (node (lf 1269787) (lf 1026904286380720152) (lf 1269787) (lf 1269787)) (node (lf 12819259547) (lf 1080989262411497536) (lf 12819259547) (lf 12819259547)) (node (lf 123710025113761) (lf 693631314334793740) (lf 123710025113761) (lf 123710025113761)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 1080987063388209180) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 9150666047623862812768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 999900283084193824) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 116557292929088) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 9150404814656219037748) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 134700912672800) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 999910180299456586) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 8855247886883911794712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1035945574254034998) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 7010438362724686807048) (lf 121510733373595) (lf 121510733373595)) (lf 3293449)) (node (node (lf 2214830093) (lf 1080958476085461020) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 1035945575730430028) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 5903633724897170210836) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 131949851967516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1117024657439916144) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 999887085186564128) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1117009264881107028) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 963886880570114100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1103512761730449446) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 1071961172301643838) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551489900678) (lf 1116976278525181976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1053954470104891456) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329612) (lf 792708308187611144) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227925)) (node (node (lf 14966595743) (lf 100059853537308) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 101165002719252) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490125))) (node (node (node (lf 106507) (lf 954846692946640920) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 117659287420972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 1103466580496564236) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 999900283486847014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 8634058110177997701172) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 134705074077790) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140754200461496) (lf 999913473465630800) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88520954929301) (lf 1026938372986011672) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 131955757547584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265145767599913156766) (lf 5903624713299868942348) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211553)) (node (node (lf 53330676293657) (lf 126450682822684) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 1117009264277127252) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 101165136805910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 117661435002908) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 1026943874704900192) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 855766399552307222) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 1080947482513244184) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 1053936877918748716) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132620) (lf 134702523580428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792661942320) (lf 855775195645329446) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 819738698689249304) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 9150593965840568942644) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 1103503967247908926) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007261)) (node (node (lf 101715094462601) (lf 117657945751576) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 1053962166686400576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 125358687682588) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 8855464095949909688410) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411765419) (lf 747685504979615776) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 136348502523932) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 9150620983040286703660) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 1103512760522489876) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 104465953390654) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 8264916047727113371672) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 1008906378532094006) (lf 16174686353) (lf 16174686353)) (node (lf 1549291054346960920) (lf 134706147213400) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3260675)) (node (node (lf 120407194820755) (lf 810742494416699420) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752076954) (lf 1117019159478976576) (lf 12752076954) (lf 12752076954)) (node (lf 1153045214564941984) (lf 792710507210866700) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 1080989262411497500) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 8855491123045232099428) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 8191210140623480274976) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 125351036977163) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 981883680853590068) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 1103492970386636836) (lf 16174948557) (lf 16174948557)) (node (lf 2007269) (lf 130854232637528) (lf 2007269) (lf 2007269))) (node (node (lf 118207768879251) (lf 963870386016403480) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 9150593966940080570422) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867210) (lf 828750301493461000) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260685)) (node (node (lf 4228128799) (lf 918833285130780700) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 8855473095452583051340) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442787) (lf 693635712381304852) (lf 15772442787) (lf 15772442787)) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 8264952087519248678956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104516) (lf 1103473177297993736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058031) (lf 999889283538681892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 136353804247160) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1103492971191943216) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 107759119564868) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346069) (lf 9150503878454858579992) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 1026937269984591936) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 999900281473581064) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277079)) (node (node (lf 14966579351) (lf 1035927976698888220) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8855464092651374805076) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 720658409657204758) (lf 1892455) (lf 1892455)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 1080976068271767580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369674949) (lf 1035953272982913124) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800420) (lf 720660608680460314) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81000834017453136398098442) (lf 98965106622492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416491657) (lf 963886880033243180) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 1103512759985618956) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 936839988938145830) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 117657944948760) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9150611980239078457396) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631447) (lf 1103503967650562116) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563640414)) (node (node (lf 101715631349897) (lf 8634085116382599184408) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622839) (lf 1035951066443415616) (lf 16711622839) (lf 16711622839)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 136353804124188) (lf 15235113123) (lf 15235113123)) (node (lf 13960249480) (lf 8486529217773582450784) (lf 13960249480) (lf 13960249480)) (node (lf 1071986469458493610) (lf 792721501253402656) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 98960341893127) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772000427) (lf 1116987274044571692) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 134700241584150) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 936856486981271620) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 810731500105793560) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3691405331) (lf 1080963973643763766) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 5534689829625983565832) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 18143888236565) (lf 954857684640038940) (lf 18143888236565) (lf 18143888236565)) (node (lf 532525) (lf 1117024657037197376) (lf 532525) (lf 532525)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 1080990361923141660) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 1117018060370149476) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 87966836375584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 131950455947328) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 1053941275965259828) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 134702523793446) (lf 16175079633) (lf 16175079633)) (node (lf 8523817079) (lf 104460584534078) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 954846689523925016) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 9150620988537844842550) (lf 99517816152213) (lf 99517816152213)) (node (lf 999919527894007962) (lf 720650714149552136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211535)) (node (node (lf 6375596059) (lf 1008905279020367900) (lf 6375596059) (lf 6375596059)) (node (lf 4362592305) (lf 1035945576267300948) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 720657310145576980) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3293511))) (node (node (node (lf 1188963496839159814) (lf 83571943604235) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745419427) (lf 8855247897879028072492) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301387) (lf 134699301781512) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317913796782) (lf 828759099599880230) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 1026938374865059892) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 1103512762401538096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161176) (lf 1071971067906097222) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619751945) (lf 8486457120597125791768) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 1117009263874179136) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 855758702970912776) (lf 123710025195727) (lf 123710025195727)) (lf 3162395)) (node (node (lf 35736342749213) (lf 100064014286876) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021443) (lf 8855473099850629562452) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 738672809240461334) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 123156108083344) (lf 1026937269984591900) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747289221) (lf 1080990368768327782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 999900282681540634) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 4295196683) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 954857687458938924) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1103478675661520916) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837136) (lf 999890383721447462) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801187861) (lf 1035911484024258584) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 1035926878798266420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951382) (lf 134705073340486) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249018097)) (node (node (lf 828746454143238280) (lf 8486529178191163850776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 123153758814272) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401054597152) (lf 666609717644263436) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 1026943867054456860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 101165807747104) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 1008905281637974068) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 134702523744288) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 130854232637510) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 8412526029114077249560) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 666607518621007880) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211529)) (node (node (lf 1946378261) (lf 1026915279751708700) (lf 1946378261) (lf 1946378261)) (node (lf 368669) (lf 8486457149184428113996) (lf 368669) (lf 368669)) (node (lf 15504023779) (lf 855760901994168332) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 1117021358502264860) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398221003) (lf 1117019159881777254) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826438324327) (lf 8781587015776552484896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 9060728896) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 8486421107193269551156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 134701315194918) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8191291221909447508030) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 1035911484024553496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 117661435002944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 747672310840082440) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 10805829787) (lf 1080962874132037660) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 117661972283476) (lf 1597507) (lf 1597507)) (node (lf 1603338648727093284) (lf 765693306419363860) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342667))) (node (node (node (lf 10268844169) (lf 819738704125280280) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 9150404810258172526636) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849485) (lf 134699302060040) (lf 121509793849485) (lf 121509793849485)) (node (lf 1076488969238724782) (lf 909828290939273254) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 117659824799796) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 134703731900490) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 8191291228506517274698) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421454868) (lf 954846692342661144) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505322663) (lf 125358687682624) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099727) (lf 1071931485487693832) (lf 122610245099727) (lf 122610245099727)) (lf 3293467)) (node (node (lf 53328528777241) (lf 119852807749660) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940565911115702338) (lf 1053958869493825620) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 131407143526567) (lf 792716004769005590) (lf 131407143526567) (lf 131407143526567)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1117009263874179100) (lf 2886000675) (lf 2886000675)) (node (lf 1468216364241534982) (lf 131955757662320) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 13355938164155175485482) (lf 738678305724858400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112161729937549) (lf 125351036682251) (lf 112161729937549) (lf 112161729937549)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1103492969312894996) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731607728) (lf 999895880608448560) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108257235091) (lf 83571339657240) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 918834384642506806) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 134703731245130) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 10404098780955983101962) (lf 8855473066865280729112) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 1117018059967332416) (lf 12819194011) (lf 12819194011)) (node (lf 123709890896033) (lf 828750301761896460) (lf 123709890896033) (lf 123709890896033)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 1117015860944044060) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1080987064327864416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 101165808025632) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 14362402880) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 819754096684089396) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595533) (lf 1103473179177041956) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 114361558040656) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 9150395792063801491480) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466531) (lf 1117010367546851382) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 675614716802023432) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 1946329101) (lf 1116987273641295900) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956087) (lf 1080981572004216908) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 828744804740546580) (lf 15772475619) (lf 15772475619)) (lf 3178821))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 136347898544156) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1103458883646619656) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 828753601907441700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715085) (lf 123159664713824) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 8412670159695316156468) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 134701583761450) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 107758045675588) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 83571339952152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1080976068271767616) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 855785093397463048) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 10671579287) (lf 954863182198259740) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 8191291198819703324692) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178833))) (node (node (node (lf 221195) (lf 117657945825304) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 981879282807078956) (lf 11879637157) (lf 11879637157)) (node (lf 130306155323533) (lf 1103469879031496716) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 101166210678822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 126452897923174) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 8855419039062914973748) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 16443179112) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2105589) (lf 1071971067906293840) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 1035945572240769048) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 136353804124224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708973726) (lf 6051198665889813790732) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244321)) (node (node (lf 53330676293649) (lf 128649974513692) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931139) (lf 1026940576170016858) (lf 13758931139) (lf 13758931139)) (node (lf 130857387704486) (lf 999900282413105174) (lf 130857387704486) (lf 130857387704486)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 1008918473160097820) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295867589) (lf 1035951073959657568) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 882787996242837526) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 1116976279532273688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 1080958476085624876) (lf 12416508041) (lf 12416508041)) (node (lf 8707854107422429315212) (lf 134699570216972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792259289136) (lf 8781505954281794551846) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013756563) (lf 83567178907672) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 1008905281033994292) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 134702925938750) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1941725)) (node (node (lf 88520954912905) (lf 8412697165899917639704) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 1080983764853276736) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 126458199326748) (lf 11476983971) (lf 11476983971)) (node (lf 14027366537) (lf 1026940570264436826) (lf 14027366537) (lf 14027366537)) (node (lf 129207851638955) (lf 747685506053357600) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385055) (lf 810742499986800684) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 8855491092258906521644) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 104465953521726) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 9150359763266782461976) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 1026920777310011446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549304248486494232) (lf 134705073422430) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3318163)) (node (node (lf 14698143899) (lf 819749693805658140) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 126452293746752) (lf 11946770586) (lf 11946770586)) (node (lf 9445746397716005126304) (lf 855785093665898508) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326257))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1117018059967332380) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 9150639028225121796196) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855504637150434525356) (lf 7674728328156437577760) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140957193) (lf 126452897726528) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 1008905279020466228) (lf 3288702989) (lf 3288702989)) (node (lf 14027432081) (lf 134701180977188) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 122058139566174) (lf 2007253) (lf 2007253))) (node (node (lf 100615985504407) (lf 8264961083723387158552) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 8486529194683838267446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 7010483398720960593928) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293453)) (node (node (lf 6375612447) (lf 954862082686615580) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 9150666036628746534988) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 828750302298767380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 8412526040109193527340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 1103478674856214536) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 90166933520420) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 14362402942) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 954862085505450036) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 134701986283568) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 936859778536783942) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 963886878691065880) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1035944469373550656) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 101164197412872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293463)) (node (node (lf 14966841503) (lf 1053942375476805660) (lf 14966841503) (lf 14966841503)) (node (lf 1017928978064244931) (lf 9150611997831264501844) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616135) (lf 8191075027137100775446) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 123156108132504) (lf 112158642372636) (lf 123156108132504) (lf 123156108132504)) (node (lf 14295801989) (lf 1080989269256700004) (lf 14295801989) (lf 14295801989)) (node (lf 1621361844068098150) (lf 828753601236353050) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 95117487743109) (lf 98959536390155) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589961) (lf 8265096202707324796972) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1103472078591655956) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 8781587019075087368230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29139004497941) (lf 981868287690506264) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 1026919679543509044) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068439) (lf 134703328591940) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884563640382)) (node (node (lf 6789122479188201341064) (lf 8855446045267516456984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 1053965465221333056) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457315920) (lf 7674512144379207122956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1035947767908483100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1605768) (lf 8855464099248444571744) (lf 1605768) (lf 1605768)) (node (lf 1062978719843958954) (lf 792721502327144480) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 98965106720820) (lf 1187975) (lf 1187975)) (node (lf 15772016811) (lf 819754092523339828) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 1103469879971020826) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 12348751942) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1116992771199598646) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275530) (lf 5903624711100845686792) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3547567)) (node (node (lf 18143888236557) (lf 117659287257116) (lf 18143888236557) (lf 18143888236557)) (node (lf 532509) (lf 131949851967552) (lf 532509) (lf 532509)) (node (lf 6913040483) (lf 101164465717260) (lf 6913040483) (lf 6913040483)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 1117019159478976540) (lf 15369412773) (lf 15369412773)) (node (lf 129207314768067) (lf 9150639029324633423974) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 909815091565248544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 136347495432199) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 1080962874132135988) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 134701315047462) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 1071961172301365310) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171532435) (lf 117657945243672) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 1035927978309894198) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 738665111585325064) (lf 15101305051) (lf 15101305051)) (lf 3244303)) (node (node (lf 4228112407) (lf 1026919677798285340) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1053959974776815700) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 8191075026037589147668) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342663))) (node (node (node (lf 10268778629) (lf 83571943637016) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 9150395803058917769260) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082829) (lf 1103492968507588616) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 855785095410728998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674638256168252833928) (lf 1080987064931844192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1035945574119817268) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 134702926594110) (lf 1744981) (lf 1744981)) (node (lf 206716307046488) (lf 6980042822) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233365) (lf 8634031073187070640152) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669479) (lf 116556688949312) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195679) (lf 882780299661443080) (lf 123710025195679) (lf 123710025195679)) (lf 3195163)) (node (node (lf 53330676293663) (lf 112155286831132) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 828753600967917590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1035944469373550620) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1117019165787357286) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 882790195266093082) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 94567664820356) (lf 116557292929052) (lf 94567664820356) (lf 94567664820356)) (node (lf 101166211170440) (lf 1117010366875762732) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 134702523645972) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837104) (lf 8781650069469870669862) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83417800140907063963435012) (lf 1053925882802176024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 1053941277307781172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135254360342678) (lf 16442523718) (lf 135254360342678) (lf 135254360342678)) (lf 17249018081)) (node (node (lf 828750302635278472) (lf 8855464059666025971736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116994424628740248) (lf 1035953265466703936) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025212113) (lf 8781316788803793485836) (lf 123710025212113) (lf 123710025212113)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 1035951066443415580) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 936849888300892192) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302663) (lf 117659959091254) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 8633895980591412068404) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 1103489671583268896) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 30238247673875) (lf 8486313005409049673752) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499315) (lf 9150539923744552026166) (lf 1499315) (lf 1499315)) (node (lf 122610379350219) (lf 5903633718300100444168) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 1946378253) (lf 1035922479140667420) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 999876089399148556) (lf 15772459235) (lf 15772459235)) (lf 3350935))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 128651317035036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173263995074) (lf 9150666053121420951658) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076833839) (lf 999887084515426336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 117661972357204) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 8855355988668131672116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1103503965637296166) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 999903577189843006) (lf 7986798647) (lf 7986798647))) (node (node (lf 7895918115861830975622) (lf 1053925882802470936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 1026932871938015296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 8191102041038283653128) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 10805829783) (lf 1116991671687872540) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 792714904183635988) (lf 125909316706469) (lf 125909316706469)) (lf 3391821))) (node (node (node (lf 1187977) (lf 83567178874887) (lf 1187977) (lf 1187977)) (node (lf 15503646887) (lf 918828887084367916) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301381) (lf 1103512759717183496) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 936849888703545382) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8412697181293080428596) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 134704134553680) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153058410315284664) (lf 1071967769371279434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573011789929414664) (lf 981902376712224792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322647) (lf 126458199326784) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099679) (lf 5534689831825006821388) (lf 122610245099679) (lf 122610245099679)) (lf 3326235)) (node (node (lf 53328528777233) (lf 123151745286172) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868503918561476612) (lf 9150666041026793046100) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 855785094336987158) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 116556688949276) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 136353804173432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407546245291) (lf 738678306798600224) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112161729912964) (lf 126452897726492) (lf 112161729912964) (lf 112161729912964)) (node (lf 10994466657705893576714) (lf 8486529189186280128556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 1103496267847827476) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011597390000) (lf 96764003287088) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136283283) (lf 774702703086764056) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 954863182198341686) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 134704133898320) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013887643) (lf 125352782102592) (lf 12013887643) (lf 12013887643)) (node (lf 141302345375905) (lf 720652912099065868) (lf 141302345375905) (lf 141302345375905)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 123153758814236) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 8855473108646722584676) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 1071957877122252832) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 123151745286151) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 918833285130879028) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1103478676735262756) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 1071971072872398928) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 810731504266543128) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1466515) (lf 117659959017526) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 8191029983444245594120) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 1302559) (lf 94566456066076) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 117661435412556) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 675621313871790100) (lf 15504007363) (lf 15504007363)) (lf 3195205))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 810742495222071340) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 828755800930730020) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 125358687969380) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 8486457135990288580660) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103512761998884906) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 909834882774548548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 963882480644489240) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 112158642372672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 909828288926007304) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 12819095707) (lf 117659958427676) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 81370840498196) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211601))) (node (node (node (lf 352267) (lf 1026904286984699928) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 1008900880973955116) (lf 12416508069) (lf 12416508069)) (node (lf 8707854109071898132676) (lf 1103472078054785036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 1071957877524906022) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1117024658043895920) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 8412724202890844700724) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 134706147819630) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 122052770775128) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 1053959970750283800) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 14362329152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 6124985642184786214924) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089)) (node (node (lf 87045020344130017658339344) (lf 131948912050204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295802051) (lf 1035947775424774234) (lf 14295802051) (lf 14295802051)) (node (lf 135255434215590) (lf 101165136936982) (lf 135255434215590) (lf 135255434215590)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p34928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6068806ca0f7076c2c147b38ec61eca83cc4e30a9541de31c82d88f6b201c3da47d58f6e1f5283ac4c508fd1db642d876ca0e701ec06582c50072021a838c027083541be0f0905ca0db03ec015506b80c2075c1b68154a0d3075c06150678052106a832c1430215418e18086748ea319fc25b426580b20992056c751015941863ee84b2a0bf037404b505d81da416e25180c2a0b30c74061505781ca030a0ffc3cf03fd415618f80c2a0a701fc7ef505185060dfa827c7c50e6541363b787c6a0970e2c1be504981c202727d9cfb3040940861ed90209f873f0c0564f9f85d23e7a823c0ed208541163e387d390ba1f4a821c2f501853f16074820a86470c8c06147c9809a02623a7c0ad1f8a04f23a5c0ad0e961d3c42d884b0e661f24033800908394056056874b0e9e216c42587330f92405420e504180c20bdc061503f80da3f841025039839601f481c503d8946160a81dc35d0f2540e607b903786ba3f7a81ac3cd062d40ce26380c2a06300bc0454a518c962942817c183041540b606884950e4540ae24680551f9940a6068849b0bd61c8a813c0550012019a3aac7550159405e02a9016878b1c2c1e25025809a025a811c05502ce04f2810c6130879407e2c5859ea03b057c107501b8e6e1f82391c0550e453ffe7ff80aca0331d2c0565017815a1d2c42d873300d13e867d08264a02b0024034484790be211c355500980aa4022809c7370f4540467ce806ca01f059c806c0cf20170154036500980660192803c167019e0b8c3c9500580aa00d40335003879e0c5a7d8c58b096d1e4e02a8fcb100e1e4c1318011000e3ec27e5c0550e761d9c7e54fc39f8609a27dbc0ad1f6e0812800c7630ee11e76403879c8f83212c3e04fff8eaa108c3e7c7b70f9d1d363a680ac8b3f02b425b859f0e953ff617d86949ff73f840ff4ff980aa031c04380671fef1cdc3a14ff581ee04ea14fc07f053d3ece3b1877c95c31f943db87488e8f1e74403874692df037c1688fb2927325bc49c8ae10222274a4b7c96f021e044c50c496f92de045448b4f9789ae14847cb4ff39eda16427f8c6cd0dd51fe642f87f890a3214c42847538ea602b23f4c85f0fd13fbe3038f249fdb03744204feb88f2026a430c86310c23e423acc75910ba1cd27f4c4a501853f9e255857e8f17036c3c54fe5816221027f1c18d01c6082a3cbc85b0f2d1e3e425878e9fc31df439bc84b0e6d3f7e02b80ad1f8a05027eec7991f920c523a0c85d0e81205678988149fb721743cc4fc39f861e3a7e8c0591fa13f6607080968f17010404b47278c9a294238fc64d1545107e3c587930e3e1c9c39987cd083d3f5e3a780ac8e4702b43a5874f0e3e1c8c39987c9083f107c0344fd590961f227e9c793100e1f327e8c21d04c93f3e0af820a9f9b0f6c2124fcb80ca001409d4fc990ba1e827e3c4a101853f067e080ac8ec7212c3b14fc58ec63f0e425874e9f831d447aa813a8f4b1c9c3d2441f8012107a3afc85b0ebd3efe0328f9d815a3e743994773906e1dca7d6cfad0f153ef60e4813a9f770c0c1c04fb990b61e2a3b7c85d0edd1f1642d87c49f6f3e743bc4fb581f205527d9c04b012d1d963b288370f213ec609d80651f5f1d7c7d6c85b0e653eae3bd8fa990ba1d627d3c46f08a93e9639387929f472194416c85f10593e863c980ad0e4e1d4a7cfc21d04c51e7e18880ad0f3e3e7642d874a9083012404b472b8e5621027cdc6cd0e1e3c543744f198d9a3c627ccc4c30d291ec636384070ab2140a397c72f0f613e5e27c872d8fda1bb439688568e631cc44304f9583ea16427c9c14b07013e4636687108f53217c3d44f8f8d923e3a398c731109a1bb27c7c32f06a53e3606085808deb1b0c38a86f49f171b0c38a86f29f131b343764f879e9e00aa7c2c6d50e211eae43187aa9f070e447bf4f8180f210c27bfc6c7066204941a9484990921aaa3f5c8530fd51dae396876a8fef1fdc431884c8f5f1b0c37947298e521ebc1b04f7d8d561fec42988489ef7009401385c69ef308b418082b29eef0bf41594f758d6a1abc38b86f29ee71c343408f7190c2218c41d4f6f8b1e3db64288853101d3dae36a83bd06bd3da61118221074d3d9e1d183a704423d9617f82b29ec70d3407e81289ec303e409446fb8e2e1bea7afc78b10b61e7a7aec0b1016a15fa7adc0b5017e08327acc009000a0004247841d027a3d5e3e58f55906e1d927a9c33106a13d4605d802a9e9f088c11286c09e9b129c22c4f4b8302082a7a4c6950d3e0bec7a3c4ab01853d1635a86bb0a293d0e25181db0af53d0636c86f88b27157c2c94f3f81c6075c0c0820c9003216c4004f3d82f63cee07c812a842b155c244420f842a02c41074f398d861bea79bc0bd04213cd607483269e6712cc3e2859f90b61f7228cc2fb0ce5144e28c86b70a2516662cf859d0e11165e2cc85970e113cc6364824f0bc53cb60ed820a8afb0f7479645798afa02fc2bc4f2f894615fa796c46b1e5712842284f2984b209140154f278da2148c3764f258dd6173c791c84f102f217c40b4f218aae1c2278fc6bf0d6e0e2c13b83809e3b10dc29a4f1b897e133c0614f198dd63c5e3878f15909a3c4e43188609e2304240d54f0f8da21bb2786c3af076a2a1a785c9ff075a26ea784c4df09c200aa783c30f0d0d3c1611382fd04f5) (ReplayFast.packedGroup 6 0x45f62a884dd0a0945ee3f488170b9a1a9427b517989ba14228bbc25506ad45d61988356a2e71b8c28d51718dc60dfa8b7c40d22db136c283516b81d216840ed8f48a2d31c6426685aaa2cf20a430d516589b614128b1c6e302960dfa8b0c6c90e11457e15683a68c33193430c515d8aa6111c2a245338abe14ca8adc0790865203e42786ec901b203440787e910a213e435186eca2b316ec2dc802aa2af12b42ca515589ba1512191c31b0645454e4288f0ea2a3103428148c9855a18aa450c8c91141453e15683a091930ebc464514d86620e828a5c22105654526040807f2281451e428882ea28b1fec8a1c8510dd945062d8861a8a6b135c29a513f80b21f347ea8fa51fae0034132513d81ba030a89dc5530a9544e622a845907ba085289bc7410f8d44d61ed9133884a44c68278068a25f076c075905aa25b015c4248f57028144ae0dc808687870b941e783c2a25300d4893c0d100d144962de8628a2470b941e787530f6a0f0a890c035084a447e8278066a23b010404c507f820241fa2bac57509c6151288dc53f1e21446605a80b3214216a62de86708b4716a438085a2a197021c8658200a22f1bec108511583ba05fc0aa511387160572888c4e30a9e15ac2a2510f83320552886c0cd0076118c0454fdd856e086c7ee510b83ae084a841c1d904253bd634783269dd317148414ee79dd2124424d8ee69dd33bd42478ee8a213171c360510785f20c9a882c1d90415440e3e7841ca2033f6c1514fad9f5a09927fac35d1fea1d9413150ff86ba03cc7cf8765027543f6002806aa1f7109c23ec4db0a050b4e169847ca1f3086480490f79f5a098a87ac32f06a143ce24887d0a1e3017c0f180c2a1df166c10950ed805e118c875c06721d33fdc04450e78e7a1f9425b50e583ca0552871c6370c5d41a62db85da8d27017c83446918d261a4438450e1818e00bc03350df8c7a1c2286ec5590e11436e1ad83caa1b30f2c19b83a6a1af0be40f3905c9e8f079c7a350d589b61ec2869c58d096543461eb841ca19f197c06150cd81f20572844c1e300be4222865c7410ef5432613280150849431e25590a0a18b0b8c2f4867b0cb53d1e1838f46a18716f42ff50c18c6618ba85fd00b203612ca85ecfe1040142ee2318088a1731ccc03450b7822e0ec404350b58b1a080200bc13d1eaa005a859c0b301620f2a23dc0e108f60262858c02504b542be27a8118a15b079c81450ab8c5e16dc2e2825aa1533d3c12d50a7806601a2816c0d1205942967d2873b2015428e36486c3072d42861838672a13f0f5c212447d88fa026a84ec1e3213703e40aa50998b5e3c9284bc4cd0d3d4256262869e9fbb0b847ee82a0a1271e3c3f050918c6e1c22847c02502060d4c12d506b8ebe3ef281fc73320153fae0708fea87c31cdc80543df87c20f7c3605039839a1f42818c0671f5e3ef2816c67d092612d2814c3070795408606882e100660adc10d82a11f9a1e6a80cc7151e710e0e1c18156a00f059c7de500382be402a1c1c6e306f90dee1bd86b907053fe61348fd39fa610927e6c73700d101b602a806c9f87015481f4fa180b23e827d8c0591f853c2e040902c90c70b8c814441f80b6107a42fc0d3096521762488fb090b70b94801485381024082425c2ef2071212624b8fcc908b01ec7fc48438386408a41cc1c3200d20de03d903080d30154034406b80aa01aa033c05500cd067603e819c84c70164131408b80f6022a150c07f0541067e03e819e834301f40d0442180b61082043c07b010d10ee040843a883b016c20e442580b61092211c05b0845099e02c826684d70164135426980b209a20a0c057028104f602b813c827f015c09f413b80ae04ea21cc0810871022603d8088811b01ec046446589621192151c07f054510f6040843c90633c3478546f38d861bca415c18320d5208642988489033214c410481390a620623ebc85f0fad1c8642587208fe3212c3f8478790961e1a3adc84b0eb51f4642d90188e3b216c38e47bb90b61f423dcc7bb0f71204640988108fff204c3ff47ed90261fb23edc8130fb520a642188309047210c411481b9086206a355c8630d55209e431882a903f218c40f47b78f6e20a2404c7b710111fd63db87f48fcb1edc3f247c38f6e1f0a403c8071071201640388268f13201c3c447f3906e20123dfc8370fe51dfe41b877e8f0b21743df472590ba1e12355c8450d55005e39280168e431c8400b471d8e3a005a032c0cf00aa01927cfc0591f3d3ef607b80571f7942160e090849fc707647f1508d8db21eba37dc6c30df53d063618f409ec7013c7b145dd8d8a17721aac6c906a90d5e364835684f7018413d45058d8e14120aac05f02a9056e02f815a82bb017c0ae415980be05620abc05f02ad176e36285da8bc71b142f145df8d8a177a2f0c6c50bc1142e363850a8a0f1b1c28345038d8e140a284c6c70a110d4e364835286b31b241ac43518d920d4237cc6c30df11bde36186f6a1171b647c54f538d923d4a782c0611e0942261838fe8a10f05cc1004ffb80be075c0c1815480cb3fec0324fb583ae017c0bd8fb4a10b01f407a81ad033940fe2c6903ea107170c01550818e361c2283fc05f03ae06040aa507d8c8a0b5a379c6db0de53f2617280d5079e0c423cccfc90f313fd60e5805906ba3fd27a1c59b1e85)) (q (ReplayFast.packedGroup 6 0x32404452c38dc60e12960c0370366046295fc75b0ee14a562f582e301aa44fc212800f002a4a5295ec06125771b7c2ff52b986ba20e285ec167217a019a95bc2c501154ad610c8262a567193c2f752b18c9e0ef490152af875622ca956c0d105c61f443a78733000a019a955c599032d4aa610e8fa09fa30ba47e852a790c23fc23d0c7250f41226e44d83b311694a96355884ca54716d42ee503b8d761ad428b48e185de40ea300c8e511b61b7c47045fd8c021ad42fe520f801e109289bc75f027544ce366870ca243111c3144ef387b610e2778c1c9241d3a4600a800722653a0e31d85da9c0700d403383f90f0a1cd26f9c5af0b9937c62a991609bd71ccc3e2841c9bcf44dc0444d63822613f26abc05d086135561eb9120871f3bc41c74d4f817602dc02f85811ac615fa6a5cdeb1a9e059c70e4d3f80c2017c02e8d551be2059c71248e180be136c28b438f80be144c47080b9016e23746ab8de7117a352c43e838f079634fc45b4d4b816e02bc02e815f03f6084c6a545a98bfe16a43004de780be144c47388dd11c202e405b88bd1be6379c43e838f079622dc1de8e029bcf02dc057805f02be07ec1098de69be7017c28988bd11c2237405b80af072a084c43e81fb02d6395a6abc05f0a26239c05c80b700c201747488d571be605ac43e838f117a0f2c45b83bd1d052386778805f0a2601847588e7b0df21b6447085eb1d8d3bc605d80b700be16042bf86db1ac7138c28b4d399ac605a469c4e9782c234e26dece9702ce05b46de4e979b8e058c6f04e9584d61d940a04d6b82ce38ea69fc05f00ba34fc1ae8d6a9d173bc474a8e8b0bce3a5a778d2a31de217a477952a38bd617b478152a180c2017c36e833707014a7e030805f065e0e0294ec5b50bfd4a6e39c87cb204f409c20e52998c4a189c2fc43c3838a0f0a94bc2e3227d4a561718fa0883f107c13252938d761afc1175291866e0e8a947c219251b0bc41324fcd89663f343f0528b803e008c0148f090a0d4a2605a80b30ce94a1e239928587ba11423bac0f50366067a3a3c2e701963f5a3a2c2bb0e8a067400280110e8d1d163ba87730f3a1d1414f8007010d4a0e29681a0878b074c17983c48e8f0b843a35281839203dc0a0527f80ae07443a9527d87ca1b0293dc17b02ad1a76174826a8d331a6437f869ca4f3073c0a052778aa610fc2ba527593d20ebc59652738b4247cc78d5271895218841f28452a4df10d430a4add95ba49bc4898113142949be087811512d52b7649a89cf02222b72936c84f102e1732935c6cf0dd149a626d92678dc61b02932c6dd071a1bda931c6a7068d49862d885cca4bf07648e6486b8abe21ac35286a30c2a3e8c386486b8abe21ac927525d8d9a1ba22e9c6a509e6174a92dc5b50bb549663ed881ca4af16dc153862aa4ab1b8c28852538c9a46262d891890c29494619a811f06ad493e2af852ea49b192c2d9861488031004208802aa4970e4403c8194a0e3006c838524986121a0a923ce6b1cea184c73f483f902620fa922c3e90a0d3eb67d680689b470b146d1524380f2065a920c7ed09ed48fe4278f0ea47b01e4217523b8cba1a5a6e1cdc71b8606bc6c2480d901a164291cc70705b148de36f8516a46b15548b252338b62173a918c6bd06ad48be26b84f8a4470e54911522d8c7e0b62915c02f226b125489a52298da248a2394c72910cd48a61b0872f8dda1cbc42c52278fda215c78745318abe14c2912c02f00ce3fdc41b52238db61bda910c1b31b3d487e7d7813aa43b1bf490dc22b045a1b0290cc6c1045a0e9a90bc07f05c21d4a90ac5810162134a909c49507b61094822843ca42303b4269471d80b2086438e449989320f6c2f68424a41f03dc3a7520d88a611642a98132a417020424b87d0a4130bbc0e98fd6a40f04841ac4e4ba40e161c2c68e4aa40f3b8c2c58e48a40b037c166809aa4071b4c387520181d2471a8ffc0e923fb076c06151fb974a0eb455251f9975a47de1d68aa890c321844264f019e023a4c2f68eeea3eb3c8c3754aad955a0eb45d84a9b95362e228f9c05f0a2547c62d885d2a3df3c1414a4a9b875a2a6a8f6d1470c2d47ae34191e98e5621528f3c84f0fd213e28f2c3db092a478e88f841ca3c336440b58d76a3bf1c5c37951dd81d603746c751db891e44c421151d9856e0a7a8ebc02f08be02228eac5ed0845474e29684388e8f0aec3a351d1809e04ba3a3c0870e8e0a7a8e7d01b096942be01e90aea39b0bfc06151cb81a6019a3acc4f50eb2019a8e4c0f301ee35e23acc7590231439e8738066a38f0764061474f80ae1d3a8e2c1c9033a400409e51c380a600aa8e0c21b057e0a7a8dfc5bf0dc21b028dec0b5016619c28ddc09305b11e6617083110f320a7a8dcc5e10c82190c04f51b785c2086c15b82a0a36b12742f38424a36719f418b51b183ba04040ae51af8c2e0edc14e83a090d71ffc43587fd1052193430a86a10e1946b606f809aa35712ac28c51a98b5e173a8d3c591234b204443551a389f246863f58866a33f091c1a8519d8aaa1c228cdc5550a0546663668f968267138c2a3412d8266006c09651978c9a1c3a8cac4dd0f61464e17f83caa3231374281518f8c661c228c6c4ab0ce5462e07084d2a31317348c3c813105d461638a8708a30718ec34f518181c2026a8bfc55f0b21) (ReplayFast.packedGroup 6 0x4e9636c85f8a7474d7c9cd83b3075627d443589fea7430a3c16e539d90d60ecc9ce539f87660eac4ff4beb8c9e2faa9cec3ab13e94e6e1d983ab14054e664e5886b13a94e5e326865517d94e5608a811312394e463268655162106c66e781b0a71f0c8434d538d8ffe4e2e26b924ea70f00ac19f915389ce1b026e7c4a9097a372e1908698962f139c0a891729603045408989068ffb157c95341b18642391c22c83dd07ca176c72381b1059e4e2a299c6b9074506c672384590a660f8c01182a505ba024c06181b124be075c1d186b90a3606d69bb936c836310d4723845900460f74013801f026214cc9c782dd08de11d4152809301864e1c0da83c903623b841d587fd06562bee1d989da83630a749a181b127260ebc4e589d713b227044e387f79b96135c78787f7249d06d614e83a3252207a41948135036a3b841d587fda6be4d241d989f51402280c4fc84d70d9a16c47be924e836b2adc0d881b526ba0ebc6e589c6836b4e442d8861b075e20bc4eb9153138106c656289c3158e2b4c3fe855f036206d46e74ab795f6274c5668b01156e4e3458b53878e32169c384925f270d4e4e1d789cca7232c3c5868ab3077a48a2299c3211c8e14cc9c5538f8e2a4614236869ea71711641ee84c527154e362af81f9077a39128c2c6c323094e2e24491b98e021a7a8b3c1111f2d1ff69c48ac08a67391c22c8027035607540cd801f07ba0f9414e8435059e11bc23a91b922ce169c77083b307564d7c4fa8a0313f21ff429945a78e32169a8b3c29d26864d249c483af1396459c4e75389958a2b248b3c5350ffb16c48b387fca70f1acc1d153858e5a13f29c1c51d09f94e069808196a6ff02f4109537d8b2a3db43774bf18c962fc29b7c8610dd9391e723936e8c3b16cc32a861ca6f708842f0536f8aa604cc9bb936ea6f30ecc4f9537787660eac4f9537593aa0ebc567537390524dc6434870ea6df154c099936d95864dae1d789c8a6d327641d78ad2a6cf21447f853658c9e480a9b1c1d501854d869ae935f87660eac4fb535d939a0ebc5635339822604544884e479c8e4ce29adc24b0bc14d6636686550b663a4430e534b909e497299ec24b0bc5461e8c385cea6730aa40d4934b087e110c9989339267a00aa9abc6cd1e494d5612585dca6a7213c37444f7901e1fa441684f70d4a186a9a8c1f512a54d3e564934d875e273a9a5c2a90352154c244844308164cc40155349a68a4d1e1d983ab13e14d164e383af15814d0e4e983af15994cc699b9330a68307ec481533f80f2064299ec0ed04920b7299dc31f05b9391e21f8443012a024c7235339854a069c0614e479c8e0a940d380c3266f0ecc1d588929dc30eac1d989fc9c970c043384e4783524cda6e5cdcb0b0e163472584f51b9d372e6e58ee10b12391a55ec6cd0da22af299bd331055200aa99ac51d15e537760ea82109b9713d46ee85891b954cce28e851f12794cc644683af115d3f360698fcc8e8b0b943a250cb8192432a887c1e5221d3f0e0698fc2a11f03e4847520d89524832936c60724d94ace36992b2a537034c94d474780f61d1a8d9c0d92365482602c9208a10f033c8435215894648528edc0d323b544b60e8912ca1ff073c87f4ff585de3fd2997c0e904214ba631c92e8a65b03a488552c181ea4b0295bc039256d21ae326886aa507073494152698d8e49a28eac49d23a942ee06690baa4030be490051c581ee4712895c0372255425e38c9096a12b18f484a50ed819a43b242ec0d710b9216e06a885a90a71254429484980b6212221cc48d08714bbe0f092eea657078496d52d5a46a4b52962c0372589495e31c9256a4f7075c93d53298c0a46a2993c3bd1f094456080911485a703841694837818e20da88dc1e1223511ee024847a9ef3188c7bc531d8132013498e532588aa114c26e83dd0a114c8e1478698a64317b420f531f8a8e1afc1d3531d803e01248bc84568fb312ac18080c28ba71f6440987eb09fa13dc1a285d2a63721443755319866e0df298bc3951e714c5692a8fb4a62712b403183e908594c4635b87ae8e971d2c001800f23c53a468a386ec84cf3a44133530f8d7a17fa986c5b70c6a1772985c16711c14c26068841ea60f1afc1c0530586620e8a981c3d708414c060ad90cd03314bfe15b8fc8a5fb12a418086250cdd107e748841ea5f712ac910c1e70afd1a7610e869ca3e3013c0984e0d87de47c26cdcd9b2442383297cc5550a0921160178844a5ef163425b511d81b6447297ac04301f205f409552f389ba151a978c5c1005510e61ec845d08714836312920c9eef089c7bb52ef894e15042bf52ed8c6e170c2228628a5d7078c1e5466d843e09ea335c66b018219b2974c2ad05ad400680081a08b3f0b9406c867f0b3d4b9e231803b019a123c1eb90d10f8e3f543c287e107ee147c259526d8d9e16bc93686eaa5cb235c28e88dca54b16bc30392a50dd54a362f6928ca5c71ac4356851aa5c3135c27b52d7a5ae215a398c7310e194b7e10283af04014b7632e85fca5b715040d552d9838603543a75217853e1e7490b4d9b837206b46cd52d580be144c05d80b725a94b5e4088594a5ab45f42bf52d3917a4b461d78898a59f1adc35f8384a59b074409e52cb875a0c52964c4ef023107b60f68310a58f154c24250bd8386033c85e52c58372))) (q (q (ReplayFast.packedGroup 6 0x4fde05880bf08a6007c04c93f689ef13dc9a453db86120b5a3fbc4a10b4113de27b81b104ae4f6c3fb531f84ee17fa3fbc7f7263d4f6e0d8825727b61fde38c87f6a7b70ebc91f84f784ae16149a584f6a77b02cc060831b08a60b6400f8098a6970c847be44f789ee4d8298fc9f724b30eac4e6523f87662b1a27bd3a32776095c0d884f70fed422e07080988fef0c8416b82d90d3e0924268809889ef095c0d884350dfa1c0498f854309ee0ecc1d589f913de0fbc92c46198fda13f227bc51d086a13dc3fb89cf138a0fbc30c89c11e1e213c40b87d71c1a119c118808305b5186619b86e107421b04938861913911fde27b851d086a0ebc5648abf07de1fdc557908b247d496619082d705b208c40418acd9c1a496423347f7866e1b841d086c124e22b0c30cc6e10a360dcc2fe44f789ee273c4e287f713a113de28e83af15a62b2455f8acb07de181c8bd934a84af06c415484f704ae18649a442578e2a095c56682cb0bba0f94938845309421a5230cc61927454d6614d8e91a23a0b7230cc4f70d8a4ff415481b126b24ef41d98e910c31095e12b92a3004e0b2c9f984529d2310d414e83b327b60b2c9518e90a7b710d41d993f31d22114c0138256a77b1b149fe82a9053a10d4380938f04ae0ecc30c8e919d223d461d589fa9d2316cc3678e9126bd095e2da85dd0bb6095c1ee8f5108a54d6621a81b1053a13dc36293fd27f64da49db82cb27b61c2429d93bd139a14749ac92a3277d4ef615482a5075e4ef4013833f08a60e8c05f83cb162e2b0a9ffc9c5075e2afa9fec7190a9e1c229fdc4f703624f6c9f9853508a54fce25084a90d354f6e1548701271e4ef6998840126794e3e27581a90a8d4d6e2508452a1171f5c3f4935a95ef181c3754acd8d3e1a5c25090628fef0fbc93644f7a69213dc14e81b1086a4e8c1d583b313f227bc8a083ef105e20cc40987db1c1a119c1188083278d13de14e843509ee461429d93a326d24d3c8a0882910d2422c9df86550da61c3c1db83a30d723e2a27bc2a509ee1c642a787f715ee069c939936c89ef10d40d8829d276e4d2427b8abf15922b1c4e18acd07de450428e882f10661fac3ed935b89fa06f423344f7a76e4e8c9b483af0d9a27144e789cd07de147427b50d98dbe17e26e7c337237d2bde2a386bf07451fde15481b1073a151c27583e308a612847a884758852011c21841b1836211d43fb93f31b9e02fc22c83e515ed3df612582d695ef0f749ad47f783621fdc23ac47527ed22c60d590d88fef06c49f993c10fee132438c85a70e123df435983a1271e22c23fbd34927e6461421a8af70fed3df60ea81d907492bde1d593fb26bd2ade19b83c907411fde9f98dcf017e1164013801f02620f741f19185036210d455b81d903be078c1e483a70d661ae49fa851b26ba2b0c57a93b7277a0ebc3fb89c0956f02fc22c83dd230a10d41d083a506521acc19b93db27ea2adc9ae8af70b624edc9de93690d9a135c7be938a95ef2bdc5868b0f0fee2aca6e7c1b11b9e0e941d386b3066e4fd481483cb06361a626e7d3f30356009c6e78458a7f70ecc9cd8a01228a27d29fcc3a103be06aa9fbc32105b14fd6237869105b122c619188b1060e1a6a9f9c1b1088610fc2a9931f034e06a499891baa7e3025416c51bb86460b5c16c8095047600aa458c3232376030a447c88f075e22c244ac3ab11294e3e254938ea7df156423584a10a06137c26e8458a62b4c5428953eda7ce06c29f5c0b508b14fa60fc81f313114f9e154919527824f742ac801f082a02549f2c459094212229a8d35113f14f8e2ac801f082a025422c84bd09114f8605f83caa7bf07e448b4f6d8b223db437453dd9e121ec2836c5030a0a0f7483653db83aa08440d580b5004e11629ecc3dd0a054f5e417881324c14f5607d8128a7a7009c00f812e9d23147474853d187562e729e7c3ab17594f3636693c8a783008c9e053cb89ca00aa9e4c1131f2d3a46748861aa78f0c8416e53c58daa0ef438753c383b20e8a9e0c0bb08b14d0e36f85109dc313ec723c7ed103914d61f283dd0bb508b611682210bb906c6723829d086a06c49a4934307660eac770939b13ea14d49dc89faa28b1b3428e914527154d0e9a19369277a14d49dc93bf93a20ebc56553bda756272a9ddd389276d4dc6304938d26cf4d9c4334a3389ce00aa410c60924d5187635d86b50a2114d636986550c3a14d43ffc829076e4dc229ac4d70b661b4c30e882f106620843ff8329146614d29dcc40924b54ec60ee8101035521ae35484f8879b0fa42f041b190d606c4723829d086a4e8c9da83cd27120ecc1d5939b276227e29c4c3b30c330eac50043cda6924da430c864d105e20a44168869107a4edc366870f076e4e241d783cd139e4eb63058682a7132b2456293890b62135c0cd93aca76f275c1d78ad0a76b4e7c9ba53b3895219c29d8c60b0c321b3498dd31b105d4e6642786ee90d706c47239399273a21aa9d7d39b26d14e76204933c9467066c1d1486b8e2e0a7421a93a310d64d7c9a4939b273a28cc1d98a44a733391c36181b1086a1c242ab9398a75b208419483a2a71b1b4c327870c946716c430d83b310664e345194beb97d62fca9ccd39927473b849a15399a74621ae9ae936926ea4e6443593ab875e2b129d4c3c906fd4e9e14c82cb052d) (ReplayFast.packedGroup 6 0x39067208ed50b1a3912720c5890b0e3902769ce431da6162c76b53f5867a0cfc01553ed8da22c829f2d3e5090d4f9e17a82b2a7c70e847bc86c09f5704647d58200a7bb0f7422951af8b6619548d79202a7b347ac7f853c18c9e182434053b98c824ee29c4c2810bf94c6e1f285daa30b29541d78baaa1bf18f48c241b183624e8a209c63f0e1106c620987150362437c9c48455094212a498d87070d294c6e86f81b108264e2498d8456a76f0eac5cb4bfd8abe2ff29c4c63d0ab2501422c931b87c64f6286fc1b109ba154420990df27b2114c25084a90e2a3ce49918430a1bf06c42a884130e2a1b1c86f4c2b850a17f2209c41326364eda5a0cb4117120ef4615531b88264e226e5c04901be025a446cb9d075e291a3fbc55f1815104e209888d1b9606c436387f708ae0f941f1802708aa12a405f80c1086a06ac9b4931b27ce4efa3fbc1b1111a104c6e5845508ae009c3fb80bf01821f6c22b83dd07ca0f8c22a84a909424d3c31f85e105961a6c38085029b9722346e580250052116406080bf0fee0aa43ed4f659eee0e826e5c1b1111a4f0431e87f727c64f72535c33714d603ec1d34acd874e3d941d147f7959a104e446841308aa06c43fb888d0826115c1f283e308aa12a405f80c1076606c421a8dcb004e1b1c0d583ab14064c6c4fd93e79b9e0f2c29985f89b97223420983b308aa12a42508435075627dc4fc8a0313ea18eca0a855f248227ea209c413111a0ecc6e5534b87622a0a6e5c5b103624d2c2ac863d0d8e10d482f93e727ea0eac4fb8a0313ea157ca0486491b954d2e2ac863d0d8e1c643844413876622341d5863d036227e420993ed26951fde2aa87f69fe71af41d046f79fe61bb2209c5590c7a104ca0b85350912116406080b5017e1bdc04b801b0fb54c7679186e8a37716ec11f85dca2a318ec92d488d911a06c426e855122a1224e36f86c0911b223482f888d15991fde38c87f6911b4c7421f84430c7e06c42a884dd0a8e069c9c793e7111a0eac1d98893237522be19b83c70741223621f84430c7e223445791ba911b10fc221863f075e22348dd531da63a4e2498e81b1075610d49cd939309ba0ecc98d89fb268627ca9dec4a90d314e4e1d989f8a63b4edc0d886c70c7e1544384936909ba151c0d38435263a4e4c4578ac927fa50d49de83a10d721af419e85f909521a3499282d9009241b2a1ac8af0552140c207906ca7fb4c6c56553938d8e18fc9fe93930c7e069c21a934f0b624cc41d7931b13822744a2093bd07421ae435e94350bf151062a884dd086a0a741549141105e2144793890322fa048c836531da6d20cdc31f81b10aa21b1c26e938f086a4d3c998931b277e1b846e786c108a6170405a802b263a4f1ca1fc55109ba014c0278508a87b1b0c19b86dd0d811bde37b82b2a82f18ec250853508b1502e1e583a0a6371b34303931b281d502630a8fa3226547d68fa9260836306c49a45241a81e3e8ca00481da48220729fbc4d718054dee566905f87560ecca044acda7ee505a403c3b3136d095e40387cc8363095c0d8863d2815298e56583ad14d11bde2dd937a836306c412b8a630dee11b48c246f78e2a1a5434f8ffd095219d422c86d907ca1bdc14185fe94c7501422a41b184ae298c56681b120bd2b362508acca0bf1c64a1e85570b4e500c82f543d88aa115c06080bf0052009c15987da94cb0eac5325139937a0eb4500505f88b244e400f905e934b269453741b194c6095c0d8871908aa0c849f9543b853a0e9aa1cc28b0d3150661d58ba4a8031954369870c901f0cac423880ea28b0fbc8bd4ad184ee5002531d41904ae10d4a0d943914c529961d88a8894c7298c5328ad1228a2b1aa1cd43907560ec453f9145151150e61d583b114f929965329145075a29ba532c3ad14c9298e56283ad14c5506ea0d83ab07622a2aa0dca71075a2b4aa0cc2570362502e22a845709420f742144acd8992115255fc2b3074129ae19b83a7156e06aa530c111127d297e35686af0bf122c62ab941a8fb706ac45883a484af297c12b87db14c218fca054a618766297e12b863f0fb6274e53083b5138d26961d68ad08fb7095c31f87db13a618fc53547db8fb60ec44d24805900a1f324d2c7db134a095c31f94188c33186440e49a587661f6e12b863b086a2694a1c8a5f07de1f6c8a082c1057a2b323edc3ef0fb5297e31e83ad157d269612b863f14be2692a1cc3b5139d207e40f884c9fdf16bc3678feea86f0c9434f54358c9218547d193c49ffb3ff434f5433866e50c63708380a85f138c92a542d8b6a50ae370931ea853150c3605427817a082aa12c3ab1619508e1d589cea8430ec45404a67875a299aa0fc71524c9507618083a0a83713242d05059864a416257bc6cf15ed50661d589a8a82f26941d689c294d70ecc535527d87c649f2a0ad2a30bfa504e13e8698a8231474602540f8b66195430a540d899a1a5252fc3af14bd1e1e3c38234a7ef0ebc9fb540b876226b2a03c3ab10670ec453c47db905e20cc40987db1c1a0b2423349d393a60ec44dc54018dc24c62535c3b514d5095ea008257280e270ca04c3b11351501ea00825707560eb44d254058e2a1284a01c4a90d29500612b93fb875e0ecc9fbc3b514bd13de025809884af06c412b84f7230a14ec1d283a7066e4fdc9ded3bd0795)) (q (ReplayFast.packedGroup 6 0x3a0a37bc51d0ded0e3e44d88dd116a22e41c788f12a8223b445488ef0c121b3c37588c1109a3c4c95888f2916b1b8c94f48a991ba018402e9143086222a4262829511820eac45a824f069e4b54a6548a9864251dc454554191ba017ca9fd03b257954f630593ad23d347a4375529f870e4a7a6a6c16302c235328a1c8c100c2017414c8321228554ee030805f0d7a1ad41c050b9870e3d4a38ec0330e3a42e21c7c38f0aba47cc46e51e7a3ce1ba2a9cd48104620a7416b553781320b72a9ac0610bf94dfe46482ad1fe5232631c88c8a4b7103492d529b891e4a6a8d9c2e723653b9e2ae8ee6a2a718cc8a950758ab241d295bc0cb256d44ae064912a9b7b153c6de527b8c864dfa8c8c5512321448e07c927a9f83015c7e04483838a448a240c4830e0e12027e9c5ed1fa64a328f1c16725363d544218013000a478aa99c07d1de154c60228f86aa5f0c84123829aaa5b176c8dd8400aa5703ac7f449e7875e279a595c9e7075e2caaa94c2fb23fd16460fc8590a4bb01e40a5819490c3218492e55278abe3e12a92c0bd017e19c2a91c15120755486a7394eaaa3f0c743328698aa3b1adc35c810a882f18ec20b91ecaa3716e420285da8e8b032c3a2437f86f609f42ee86bd0d6a0dfaa8cc76f0e69545e2fb86c0aa2b05240cb537f8b76090c2ee4c0381664dfa3fbc7f71805544e0a2810aa8cf0cdca6e538b8dc6519a3f5c7eb27153a5e330862a9b7b15ac0994d319b7a351474b8d30a2a719743154e998dbe454a72fc63b0bb9368e74c8da31cbd4ef694486989d3b079c1d14e65897a4ef26dbce651b6e0b1474e5267a9ce499aa88c4a30b01499e2719266aa1f0bd417d862aaa1b07740ab523b8c7648ea85dc03b2175542e1988352a7e7077408081549b7f0f740154d3d87ba4fcc2284d339a7a373469981671b7d542609e800b0fa13796079813c9a7b541c69e816d1bc9541e0b081631a913b9e24b8ee6aa0b0f8c228550387020df40f18156aa0306c41f354ab816252aaa7fc15307013bfe77f854aa9fb0c1c33a54fb9cb235cc74f8e0910723a4aa7cc32f24cd53de221847e87070e0c1bd54f59646157c59254f38dc2539c36054f185ee17eaa77c38129db041436054eb8dc6454aa74c333066a00aaa73c33929cd3fae0268feaa9cf0cec0154f178d9a3c5a398c6cd0e614ab602c92ac9d473a8c2c68e32a9cb49441ab83330055538e595865516513afe75f870b1d455386a668b7ca9bf1b8c273833b0d814b0e97d857f0af2079496154dd8dc63e4aa6dd2550dc61afc1be497792ee25e23a5c05b0e95536637286c0a9af054c8b94b899712157c5c954d581fa03fc36054b18d9a52c2a69c1db0b0153463678c18a82f1bac7f89416a99f15bc2d15367a6ce44caa66cb610a42253aa65c0190046017420d842e979f052c1c5924292ff2f3c290897ea993130c2d154c7877a3c62491ca8d0a42248aa62c64b174d439628b90e50a21530e303860b162153062d88614a97f133421854bd899a1a62a5dc2f90795521636891f4950f521454354b987562c6aa5bd4a306a12dc626b8b70a96b19348f5925ca9670fa493654b18daa2cf2a57c6d9295b1c5c3d754ab816a160a161c6050c960b0aa54c52312d55046a088bcaa94f1b7c36092f18b7e4bc283ac63d080e41d2a26c5c1289952967bb85fca6df1b349b754a3847a093401554a18dc209dca4fc5bf0bfd52761e58307060617f2a25c6e32895526e31e8488a37f13948df549995420eb45ce549795c212ca161c2c3107a205c4169233057a52029ebd3d72901485e1709216901f1b444075495853a192430b5493864a134434c4f238dd23c8c91953198a4225e27b2c3371eca4c62a48c64d26e5523e26c832d108d469e8d38710a91b0cfc56650b1809e42c2389d4811f461c4aa45c1fb0a3e1642a44c10d02e9461e36d8f8a858716c434182b90586461ca405487872a1be2a42c3ab27f92a1e5438ace9803157c60049778abe25daa41c55f16e14dce9b994818b62185a38fc6550e3d51fe9c8864b1629486690c8acc950f0ec45435033897240ca276c02909d9391e27d8e4724c15086a1083ab14cd5086a108ac8a8fb043427e483390662b02a3dc69f051610b2a3cc049025d3c5e78b86eca8ef0eb44605475a42203b40608326a8e703ac1099471817e134aa37c3b7053a4532a36c4e507cd51ae46888ab875a22aa22ac4a708a951a612785dea8cf13943605465894211528a1c3ad11511fee2af86cd0a3a450c3fd88670a623e440cd83b72609518e21a83e908fd51864168f13235d1fae3fd87eb25c1517e32693c4a8bb0e3437c5193874e464c1d1545b861e1a0aa2cc4110bbd515e17a83a0a8ab193436a870ca8a7129c2295451853a185aa27c855104617c2a26c2710bfd512e1c58f92853f086c390879b053d51262ff8281085d511e11093e6a88b16d42ef54438dc217faa20c63b254550d631d85e29edf3dbc376540789ae3c72298c4d70a6147b612885e294cb47b437549a594ca26924e9d40713a52f865f0852312e90d7e19586d106bd505e3678b149dff129c2c04ef99df239642c58efea82b4fd41d04b4f8d9a1b443678b4ea81316cc3258616a80b17fc2fc82750ce12ba657a855f15d13b5e76b8aeaa7fb29b41d68ace9daf148c4984ed5a7ea0e8a722c0b50af5) (q (ReplayFast.packedGroup 6 0x57fa195c10d15da2d2459a86c30d921ca41958abb07562cba195cb3524ba181435986fd0d861c0c364832b2bfe2c62195c079166a49743028361065631942f48c77060e3e12195c15f006201ac39c87bf0a4e13c419543618dfa1b0c381830505ee1a5c9e7432b95da49742d7836106561b5c59a8aed24ba16bc35686b1108e1eb4af88363026a145aaf8c3b70bd617a468c8f858d6650721b0c32b0dae1ab435888470f5a0d8409a85150aba0cac36b86c3108e0eac4328f851761497636186c50d924f445864b4987164972394d5f50d8a1ab435886070c12580428e95f10a2e144409a814b0aba580c8b58b4918960cac39483bd1735580e36286b30dfa1c0caff8c2eac031acc37e87032bfa57fe18e869706020c1c1d055f18d8a1b2457f916b16152cd65768b352be157f636286c72bfa2f8e304860b17c557f636286c72bf72f943038becabf31ab435881490a2a076c0c854378dfa1c0c2689436966b01e4afb95f50d5a1b1c35885170a2210c40a581492ade3c6cafc860b166a28ec28e8a1a966b157409a86c9166a147408a8b02966b1b1c3648b3516d62b8c5fc832b077a1ca2afcc6c70d9257e49a486c50d92147408a8afeabf31b143638a150a3a28d2afbc6ad0d6214442518430948f2c3408a8a46abeb1ab4358805f0a2d57ce36186c70d9257cc3028bf7022a2c62af9c6c30d8e1b245f78115162557c636186c927752bb63618aed16fa1b241d58af2abdf130421855ed863a09cc14c4aedabde1b14af686c92be2182c5768115144957c65788115145557beaf685210a3a57bcaf8897910fa45aaaf8c7050dfa1c0caed84cd0412081c2d088b31e9157be28e870522d2576aaf6c6c70d9257ae56d83ab16c145ae38286fd0e0645aaaf4d5290d2945ae266909722d645a2af3c52112f5579635686fd0e061ac405a84c12bc73d2428855e18d861b244cf81131625577e07080db0861577638286fd099e08242d549318d8e1b24498890d022a259a94fc03d253d576e36386c914462bac08a8bc891671b1c36488d711320454459497792ee2612aecc6390b7a18aa532c5b30c96182453255d781f64caa9edc29d27b55756184881aaba70f8c29e8458aba35354015437d8d8e0df41c081e329de49a40ab517ba2f64d4a499c951075624caae7c2a9074d573612586430bb95486a90802aaa5312aca9455cb8c761a52ae4c293052a01e41cb4e9d83c23a72ae3c4e32a0957162c58202ab87034c0678e2aab83015406882e10159404e8099008ab7f182c52055bd89b656ee371814b0a2d56e62af91329f5703cc0e18faaab6f153c0d555b580a2140aad6c64d0c2d50a6a1483a6a2a7013c7b1812903520e8a705c5bd22a53666ad68e0b1b3156ce32085e2ab6303ec07f85469ee7181432786d31ee5449632e9124ab5f0c04a9555ad83723662ad5c815134556a617782689ff317ac1778ff8a93f1b7ca26949f0055569e31282b2ab4b127499055a3818e01a2657c1c501ae1d5263ec5590a1531ee63e8caf037231ea63ec1b3035a31f2861c671218619ca6e2cd911b8a06bc6e64fd3893a08641eb8fd29b3336740d68d98ab43087424e8fd29c1706cc70551e9a3d21a1aacfc3070ce134e669c817302ce37eaacec0250251566e0178086ab3303dc09e5597a9aa04a2acac4a70a824a12ac9c4a72509564629581aaa027404c188558f85ca3edaac6c5eb083d562e1ed849508494f7625093dcab1307940ad55878bae55aa3ccc21b056e1e627d9c1c31f6604eaac2c1611b09560e3e18748a8bb1b74a2e50b5946e24540fd89fa9e5f07947974ed381ae42d2720ce411da55436080950c9ec3010c7b05581808604baabfc0e3042530b66168be30a3a3102947c5e9251e1e543db860ca27f44fc212800f1f4300547d04b95972a07ec0fc890c972b253c0fa89f2947f28fc5ca895d03ea280a51fd57f147e07cc4c9557f83f607e448e465b87ba514a12bc2570cb537f631a8dfcaafb1bfc16b557b888e44eaabcc0f902b155de0f1815aaaeb052c0cb55738d9e4262ab8c05320ce096aab7c5110a2e0794061956d89a201dc218556b80a6096aab4c6db0df1559ea74802b02360d4aab2c1250a0d26ae1d789aa87cb1aec2a3854b07ca514a547c4a708a1248654789250a3a248254eca93153a147c4934a8f8a461484547556392462a5a41fc83f0b9955863279329107e4eb2aafc559091155761848298aab716f42fd5539889e1512414c4e70a2d20569b2881526511e7e06c84910f3d206e2d8881b105254e42e7555980a636fa8c5c46f2315555e02f8ed5020200aa759c5ed0bd23aca984c2e3261113ee40b87e90baa0d1427d47298daa1ca47c25555a25e1442aa9c1d501d63f1aaa8c0d9062a12d43f287a6aa3300c407a81ad019e067ca8c8066aa9f07446f2554d89364342aa5c48f21a15526073805d03ce416aaa3c2fd0185551624a954387b61072aa0c0f50382067a875c46121d5532e2c481c7210d51de080932aa6ab128423790490132007c02592e908a51d660188758a5e707440a0529f87ae13d41fb4e4b8c4a392a8a1c6390b6e4d526fec5b70c5535ae2a892f291e716f446448f191a21b6c45e48ef84c217c2476c8bd077a22da46ecdfd1ad63592460c49d04323f4a45cc4350c5122d6312845291531844337489b881a) (ReplayFast.packedGroup 6 0x1e6c88f8d7f04fe0a0c6be8d830436476288fc39d1b02362c9f981851a56057c88f90ad1b2d447ead091d50012447ab20d28d1b1558fe0c28d84ac7b17b41eb849d084958ee1688feaac73242c488851d123558de1a88f8f009e04aab1ac5210a462f626e1c63f06424c7a6cccd991b8558ce49683b3120d58c6336829aac5f38e46a2816b1bc136ee0b5817102e636eab16c2d526f558ae1d789bcac530ebc4d94a9d92422a724bac9d912e9589ea739170ac4b059c09f4cc7998e0cac647562387ae46d2b10c1c3027d4bde24792f6ac3f34a4b0ecd170bda3362b0dc053083548960639224ac3301240984d0b809a1b143638d0aac2f01440984d0b87ba342a833c6c50d8e007483350e781a6439a66dccdb0bd217ac68c4cdb99b6179c667561595c212d2b09c1a72609556e32e955aa72b004c20e4a61874e077c1d049d9a72a29844ec56118d7a188c1d345378c66543c330869688e311c429b9592ac1f08fc986560d89b6224a2c9d1a50b25582e3808484a22706648898190ac1312c42ca5607849e1034a22560589ae044427c4dc5870e3e3a6cdcd9b1b89580e1279440ac03103423e54cd81b21e62491c923075a5332affc3210d2d57e635c86bd0bf157d671981671bed4c3e35c930eabe735f42e58d88abdf16042a7854aabc706bc10055e18f9e32ba7fcc35d1ff1577e424904da09a4a0a2edc6410bb54c7698e9260abbb0b3417c83a703be030aaedd56f05525052ab7c02b03523b52a54c2ad25d24cd616d80df01314c7e12382d692870fbc930492b9256250c08a8904a54b04444e4516b8d5e1ab498f504f8dfa1c0c34f4af38c0e267256dd4c3161218245854931a08217ea497c4730f9122ce3e287ee8ba3095c21144f1a09e55121a1c32121290cae1958adb0d8e1b249a4432b916624c436386c90d8a2b74195892f09ea2bca195c8b3065624c41d9834286c71ab4358857702a614521a1c6c70d921b1456e86c31216246c48184f509e20d8c48a85af0d9e1bac952884f0686205c2e850ff8e0a1bf4a5480c295e71b24361893d06c649b449b4adb8d861b2429081130222275a498c6c70d9224c457985211422043c56d4cb185e20b8c67648b3996222ca802d04f00d5379e974937a9a1711cc20d4cb180f231ee217843116fb577c23c87c8916701e40af832b18ea00c403588b30e661f1468e8b05aa8a345a459c8b3021a01e40cc838b03221ab43588b05236251dc2884b05916631ec0af803100d61cd47d4832b196603d408b8c8b07622112459c07902be043435686b111662df4afc8d0b0a2e060c5828cf318d200c403587330e6a1f147d4954519ea379c64292c128ee32c2582c10d00f22df4afc88b3160a00c401b8c5d1bcf03741084b0596fa1ac43568517030601e45828c689a1f0334aa2845f1bcd2c161958b0500f222cc5be84f502be01ac39987c51a1d291e36286c30d92291a687cd0f2bee10c468b80eb09a655142358d1c9a1b073c6f24d0ba2d62df636386c92bd622cc3618d0b0d92147499a83ab16f9342e3648d0995d60eac5b94c6b81a64012459d56f11652bce36186c915e522ce45982df2bba01e40af832b0e0a1ab437e86b10b42130c63587c918ea345c6458d270a22126c063874b039a07440e98cb3195a341c1e391b098d71c1437e85a1098622cc060807902be1ab435895db09ea31ac68680310a223424035849b0e661f143af9545083a553c68583d5195211442a391b1078e43faaedc58500f2057c19585250f7e1ce46878c75007a01aa459c2072ade22cc38286fd1e361682ab7c0790b3610c2aaac45f1f9922ceafa88b2960b2c14a5fc079297d4f3e38286fd040e4b962b985a49d2f1abc3818e96a1ff1ab4359827320953d260f385a495e72bcc36186c717a604545164b35abea1ab43589554960b0caca1b815f00f257bc63a803100d61ccc3af8b05166a3d2436186c701864f3c97288e49e9306fc0eb8de519592cd60af86fd0e060c7434b8301060a0c1c66e8cd90532341c87f818319592c160af832b00f231d4018806b0e761e94af794370cee043437e8703032232ec02f8b0501860c74675869710b60c1c6834b05865632ec08681910292079469385892bb52bb637e87032bea1ab435895e286c302fc37e870309463d22195caed2bea1b1436186c906560d8c3d68361160a2cd4af04b058d8a1b0c3638f8486c30d84582516b8d5a1ac42884b05abea0d8c3d686ad0d6245ac5829437279e02fcab755e58d5a1ac40ed81d70a294f3eafa95e5018545aeafa916b279d52a62b892728f5b1b14a5485212be645ac3d689952bfb18244cb55f38a4214749998607131152a636286c72bfa45acaf8860729522f62af8cbdb0a4625b259acb35161a181458c53338a3a14844c54b058d8a1b0c3638f850d861b2459a933316094f3e36286c30d8e1b2456e87ad2be6246c92eca1d0226275a3d6d5fd0c16181c3d650338a3a14844c74f8597ce2fdc3028bee966b1b1436195e10226268430289988f5b14844ce4363abea1b1435786ad0d8e1ac42fc85ff0a2e144413b830503ca12ac0aa801b004e030c03b8431085e40cc20d432b8d5e1ab459a832b04ea17fa195cb350d861b24195836328322c4a1b1c6c50d920d841b18729a76e2c221b1d5fd0d92182ca61811514990d8635986fd0e06))))) (q (q (q (ReplayFast.packedGroup 6 0x34c06b95a684d7362c7de8d8f091e09ac6bb81dd1af201f40df87b51afe01640eb8d7b01ae078c6c382ef1fae3f540f28d93017e02f480f8677084647542f286731b2d09ae6c88fbd1b1e123c3da8d7f1fea35ec13581d503b234ac6bc8d8701a6212a7facfbd1b1e06fc06b858d02d23fd43b1877d25023b4a7fac1690f6a35fcb1096932d1d3ef67fa8d831f7a597c6954ff59b2a3ef469587a71af61ed46bf81bf05c603542138d8b1b1217ac1eb913f2d221e543e784209f7b36543da8d7f2616033c6bd81d703aa07646bb8d791b0e0d74b438fbd1fea3d54003873900d54c2e98587b51afe06fc6c585eb227e0bbc6c396952d265a5e7d7900aad2b07640f18d7b02ce35da985c0a52616364c24d8d8aa6171ed46bf81bf03ca079c0ed8d772616361ab48c0ab0f6a35fc2f5849b04d2364c0f281e71aee5a3e1ae8d86a6174c2c6bd4fcba3c234aa3dacfcb2d0e216c3da968981aa0344ad3cd7b0f4e34aa3dad691037e02f46c2828704fe34ac6ca8d7d00aa5a3cb44873b1b261e94b4a8d8705ca482c6c687b51aee075c6bd83cf25fe3f2418b8d81056a365c11395a68f6b361414396951b2a5a246c996910ebe1ed46bd81d523924b32b4ad6910ebe5a4e0df81e303be35dc8e4813cad231cccb478fca862f0b9c18b568f80da216a7dec1d703aa35dc7de8d78acab59546c3568d81a6124480b568b8ed21f3c211568983ca079c0ed8d770f6a35eab43cd9123c205cc0eb8d7a9f97167c695485bad0a360a3dad68510b6365c69580cf1b0e06fc05e8d8320260d6c7e587b50785404e6958d87079e0b9406795a11afa00cc80982b5056e36041138f050566362c2f28625226a363242dcd2b019e361cb428d830cf6216c3d195a10e6e40246be56858506361218bc67b062d40162f3900508455a0e0699016ac8b0b84b418d82a5bf02ac05182df07b64b7c2f2866d1afa00cc6f58068abe7078c0ae52df814644d4019967c84cf17ac133528f89624b7a940c3af04093fe607486929ebf12341ec843a900b36241eb88049d2b0a14b2d8d828f4f09ac2cfc2871b0909ae6c8826b1afe3654071805d0f4e36242cf8d8f094a362c1eb8e951b02497c1808d87225e1a4c6c98d7709363fe274acd7f1b2a362c2f587a71b123f443ca87cf2605167e2cf8d9484d709ac3d3cd911b2a109c6c7859f8b3e362a135cd951afe365c3d3964304d51e9e6ca867b2cc109ae6be95f3251d00460e7805706ba1e9c7eb8fdf0f1e004413547a78016003474a47658cfa036416f830305fe35fc6c096451afa3f447af96588e4b0b7c17b82f91afe361c10e835d04d61d9494043159aee0dcc6c342399b16365406280b5016202cc11c8d2b01ce038c82b8d8f1af6360c33f82e1056e0c543d387e525ee364211cc21b0462362c6ca85e5018a02d40198069226a1ccc39a873b1b1a1e5cb4287250f4a360c17082b7236e08e418a86112be619fc1ee8d8f08d6114ab42c0ed1b1e00cc2f291db1b1553b608194ecad0703b46c791131b1603a46bd80e51a5603b46c780c523c559a60af816702aa35da8ecc2e123b141fe0e881cd038e35dc6bc8d7b20fe59a469554eb860631e401281072d061b04a7586df04f55a0e01283030bea595413d56818f8a59547828d8b0bca108a80fc491203d59fe6958d9102e6402aaf7c1e70c4a57bc2c1567d9b0a09fc6be567bac8635f2b3cc013002a04f43b28264acef1f2c3e68f551f4a04f40088264aa131f843ee87632a11415e02e9056aceb071417287d0ac7f01fc1758fd6a14b42940c1c1831b09411e17182e91b06411c6c050a5a14a363c889c48f1b1542960a58143028e42940739112a14b051c02f815f06b658fc695819906da35fc6c580a50156122c24e8d9701860c046c0821d214a098ab39cd8506da35fa8e1c3df238559c66c2836d1aed59be0f28156acdb1094b35c5eb1b2959a66c180d9006601a439987c5223e365c25495451b19599e07191dd1a565996019965cacc700cc89a5549893655246c9565d81a601a22cfc0e300ba123c02d9663001e0f6c6c696652cba12a4b3385eb1afe0c1406181bf03b607646c98d870b0e167cb305667891e108ab31d6632ccb365c8d99660acc7123c20e965d81c6017424787cd1faa3e943f096632cbe360cb2e8750acc73f543f0848f0956364c2c387512cc3360cb2fc28f1b091d4606c8750acbb161c6c981db01860b7c18083051b0235fc10e85eb04c9596e8d98d94acb30adc18a565786da3612402c5e72be646d4402860caba7129cae9565586d23612954c07f2551594e6c0839d1af15916b259644aca317b424e8fd50f1e593e212964d802a4a32b25c0d92c930bc4ad256479b124f7623593dcaa93123caa48d8eac8b34acb21c28d1b093eb6001800d1f594b2e8058d2aa203116c8808d870396073c6bc94771aed440625380a1014e431ca7e86770c22189425a8d8122021f7a8d9d6432366590c173867d01b24b2ab21c5e7091e1e8c7ea8422a23f360c17380d92b4a35fc88f95a184fe361288fcd8305ce19f406c8d7d006601a439d87a5062a0eb418b5119ac2253f2813c48f093a363c6cb8f4724e2132c88c4ffba04e35ec7fd8183020235e40e58d8721664412813c1c1038e07146bc8d931b0e4fcc0af81851a56362c88f8fd50e6e409a88fc39d1b02) (ReplayFast.packedGroup 6 0x30c6c784a30942364c8968d8c8e47362c0828d7701e20084012826b0e4640bc06287b52d12363c6c182f720824a0482e827b0942365c6c9835b1b1a36542f3912ca05f066c391902f020a35dc0e4807d1b160ba48498d971b0a0a1c826509380fa04146bb81c905d2066c391902f01e20094182827b06b63f7a817cd8b020a0084012826b0916127424d8d971b260c1413d80c30676042c275902389ce52aa391c19b020a40bc8948d8f03361c8c1819093020a35dc0e480f1004209ac252952b018635ecaf780e70e6634ac3af9022a253066c3918303212617940828d77039201f46c5805705d2123c7ff5093820a59548175007820a35dc03e81c901e20ba47ef47238336362c0828d77004209ac81783052caa1c8c245848f0186363c8ee95ef01da039c6bd87331b0634ac3af900702ce0d6c8094723820a066c81783052caa17940828d77039201f46c582e91b0a0a1c3918d2aa05f5474afc85f90d76042a7fdc2f905fe360c6c096892551167e2cf8d7e9f9742b46c34fbd820a35dc010826b21ae03b46c3904106ba35fa7d6d6970279308e1ce8d8090970ba47828d8100fe405a18bc3171aed1e368948d88896b449c0038262862f0c5c7e543739f5a3ec218bc7a7109635ea151d6851afd08763b8878f043a07de1ae8262820b04140fb8d9706020c1c0808103075107de0fb878d020a0c5c6c182f71afe0bd41b941f7820235e408283171b060bd46c082f71afe08740fb80c105d203c40138fdb0ede0a8c0d086110c2614ac22c8d8c862f362c25a8d7f184634ac02a81011af204141818d872d1207dc059807d05d209ac24e87530f4a0c5c1e78d7b205e361218bd689062e3652611c105096a35fc18182fd1b02361c3d38d7b079e5a243cc82811af912d6b2f968903ee01640808d7900fa0ba47eb96511b150dce6c0821d2c8107de08280b3020235e41748021014207340e081cb1b2635ec6c38f470f4e0c0c6cb8d2b1afe56946c541059b1604146cb802104d607dc06180c506e635fc0808d7905d217b424e84b51af6070489f44b5818a09a63d395a51a5504160808105020631e413484b52c221b0225ac26b2a2e361c1bb83ca84d3008413581f701860314a8b8d8706e635fc082810105d2009ca7e86710bca19dc6c58c231b1a598c229845b099642b46c7835b091e12d484982689847008413581f7018603141b98d7f020235e41748495227e07046bd87a7083e34aa517c36b1b0907de7fd83731afe04046bc81050f6a59546c78d97094612846c58d930a9a36342f6852d03ee34ac06880cf1b0635ec7de8bff028a12fc99641f79af21ed46c784a11b1a128c6c9852d1b2e17f43d38d7b1afe1ed46c78d8b0bda28bc0fb84bf18453fee24595171b0e0ba4b268d8506d63feab26c48b06e635fc02c81011af201f417480ad0ea63f5c3b98fa51faa59b46cb8d8b0bda59342458424acdb03c425584a92506364ab31c45908a6154c2a35655804209ac06287b5018612946c74fa19f421092a8bc101076e040c1d14373acae0dca948c033202d413669587231857179c6ca43739b1631e40828103004a09ec2fa8d970bca04046bc82e906e6167c695904d252207346c984a7094636346c78c2b223d413624e80f10f6a363c25084a31b1a364c1ed904d08494a4663c85f50b3e34ac6cb849d0bca01f4391437398f20414081802504f617d46cb802104d6030c1b98d2b1d2a039c6c74373804209ac06180c518f20414081802504f617d46cb849d0bca04046bc807d05d21c8c010826b018607340e08d931af647748ff911e85d3009463c82df05d24a446cb951704f60dcc6bb8103020a17d21b9c2df004209ac1b992911b2e0094174951704f6199c06185e51b1602ac05380f12caa01dc695813d02ce108c6c28d7b0f9e09fc39e96671af9595616f802505d2545c13d85e51b1602acb4555ef9b1e47740738d7b1a56059c805551785d25a146c182e52ca930ae6c5827b04fa17946158d7d2cc634aa948d29105d10dce17483731b2e4a46173885aa5074a0c6c6443da52205021b9c2e905be03c4012843d095612a46c58d931b1a545c13d835b06e635dc97992919eae55121b9c02505d20b7ca8b827b02020dcc9485517887a362c2548d8d07b612ac6c982e9015603c4013801b004231e42f284250f8e1dbc9fa92830bea04246bc443d85be00841748027003631e49fa843d0cea17d62fa9516887b009c16f80f104d613ac08484e708b235e46c686750bca362caef85831b250ba616f8021004a09ac6bf82f105c60ba46cb8d831b0259b421e82b3064619c221ecd7f05d236041778d87073a009c010801b27ea59b41788d97004a09ac63c8623087a364c3ea84e7270e143c08547d5abde13ac2c1443d9afe0ba46c082f11b2e18946c6861105de361c1ce8d7905c6360c13582df2cda415c6958021240235ec05580f10a5a4a0c3b887770e6e1f5421e80091fea3642b36cd7f05e2365c2548d8d1b160f6c2558d9305d236041778d87015603c41ce8d7925061dc47ea966ca08f0bc46cb826b094a411ab43c0a703a63fec1b58d86a03f071c80f565f893a362ab10c1cf00ae1ed4399800b0fa20bbc172885b1afd569e019827d1af94c2e17d9056a5030bec7f44ff5819e05cc0334fbd8c9217f234ecfa50d39212e0b48d908f6b)) (q (ReplayFast.packedGroup 6 0x3c4010826b001e364c008821d1b2e1c9425580c30212363c8ee906f01ce35ec6c18d2b02ce4b62084c011001e364c1e281091afe362c0828d7705d209a46bd81c3093359ac89f4269802208746cb8725001e364c1e281091afe362c0828d7700ae0ba401087a72a5234ac6c1901504d21f343e78fa50e7a12d409c900a84d3362c0848d7f004208746cb800f1b2654a46c187a71a564c242f281051aee0ba402b8011078a1c9480a84ab034235e40139545083a363400a85412202114210ec011001e364c6c581091afe17b41e281051aee0ba489f81c304d235ea008c1091afe362c0828d7705d2087434e87231b2e17b40088d8705f20bfc6c18d810eca3f446c787950f9e1264b1e8d8d0afa362234ec0c1021235fc0078d931b1604146bb80f101421ed4b448d8f1b063ef417d82f50282365c6c087670bda1a72391c1091afe04146bb82e901e20c1c1808d871b02073c1ae9052843b04246bf800f1b2606846bc81051aee0ba407885411b1a020410e87231b2e0c1c6c381cf206d1c8e10e81a11af2003c6c985411b1a14ac0848d7f1b1604146bb82e90bda00449098d870c260bfc6c0421d8182003c6c981051aee03c405087b52d12363c6c18fbd05f60bd40a08d971b021d843e987228213042417e8d8100fe0ba417b8d832d1204146bb80570606361c0e78fd70ec603c410e8d7b0e9e210cac282871a551c8e0d08d791b1614ac2a088531b1908763d38d2b02120bdc6c19689020a35dc1818d87039e0bf46c0807f05d20872084c00f1b2606846bc8109020e04146bb82e901e20084012826b18f20f143918d970bea1c94255827b01860d6c7ef81cf1b0e53ac0d494aa8e471c8c3d98d2b1b165a1488f47b39d2a362a391c00f1b260f140828d77004209ac6c7912f094635ec06181c301ce34ac0b38d8b05d21d2a1e2c02104d603143da80c30946363a007c3c51afe003cb44885a801f06846bc800f0e460d6c01283c51afe0c0c13d839d1b0201fc2f281051aee07446c5805705d23ffa391c3c51afe003c18181051aee07440d08d7905d203c43918fdf00fe308a391cd8b2caa1eca007c3c51afe362c010826b0e46003c06287b52d12363c6c1928105ee1ece6cb8c2b205d003e6c387b31b1603c40828d770e464bcc3b487cf0ec60f146bf81d1034235e4083805705d200947ef963f001e360421282fd0bca1c9413d8d9722e21c2c47447b38e46362c07881051aee4bcc3b487cf078a35fc0e882e90506360c20e9689001e3f7a391c3c51afe04146bb81d11b160ba41ad96851b063614b44828704fe34ac6be803300d21cf442590170f9e179490743c5878a35ec3918d831b163bc46cb85ed020a35dc1748d850f66033c3ea47b383a244fa1e2cef11b2e1c8c6c181051aee03c442482f91b0e0d741e287b325e521263918d8301d2362c7788d970bda04146bb81d1034235e4174802104d63e843da8d8f2aa63634424820b02be59da7d0cd8b1de2365c2f681051aee0744174913e9de31c8c6c181051aee074417480f104d60becb2a87250e9e3bc40af8fc51af51c960d08d79004e1c92778c7231b060becb2a81051aee074417480f10e9e059cac287d5851e34aa391c1051aee07446c587231a561e9c6bd92951b291d562f6913e87871ecc1e14723ad1204146bb81d11b1606846bc82e9004e44fc2f68d970e461c9603f80811b023634254862503521162391c1051aee0ba40e8821d81e247843a741a19b1604146bb805705d201f40e487231afe1c946c187d52d1217940d08d9309361d543e78fa083433bc46c3872500421f543918105033654746c581a1092a363481385fe83431c946c1821d004209acb448ffb018604146bb81c900fa066c02b82e901e2009c00d874d0ede4fd40d0810b0a56408a778c7251b061c8c6bf81051aee0d747d847258e4a365c0828d7700fa362c174802104d60becb2a8ffb0186415c07480ed1a5635ec6c78167091e3bc27fdc7251b2e04146bb81c900fa362c02b82e9091612a43aa8d8d0f9e550a3eac7251b2e04146bb81c900fa362c02b82e91b065a2482087550f9e1f5425495431b191f560cd80270036008480381051aee31e4135819b2a3a1c946cb8d83043a3fec3918d7f06ba361c3ea8d930042030cb4481c905d201f402b90410e9a1dbc07892890c4a4a0a3eac0210186009c00d8025251244649fa93870faa0e9a820cd83043a1c946cb819b1b16009c00d802104d6122c24a80c31b1a4a243129007a7ea0e9a7fdcd83043a1c8c6bf8d8b020a35dc010826b1f62361c7fd848b091e552406191dd1a5620e46bd4ffb9b065a248034fb1843a5a243918d7f200e362c0828d77004209ac245848f0186363c07391dd1a564ae46bd421dad121c946cb87231afe04140cd951d1aee07246c582e901e209ac06083070602361c6c0835d043a401c0d0849b0a56364c41485828e4b1c8c6bf81051aee07246c582e90bda127482087251b065a247d8835d1ff6361a392d0411b161c8c6bf85ed020a35dc17a87251b0141066c587231afe17b4078802104d6410406287b50186363c25184a11b26577c6c650419b1612743918d7f0bda04146bb81c900fa015c17487530eaa3e943e7964e9f63362c24e81051aee0724174807d0e4635fc2f68fb0a05f362c0828d7701e2008413580c50f6a) (q (ReplayFast.packedGroup 6 0xd9c6c44315814603142cf8d2b00aa363c8ee80ed1af6120c6c142a3802a35dc0e7859f1a56028c06280af001e31e46c2836506de0a8c9488d7c8547087c8e14269802a35dc6c381cf014603142cf8d2b11c2099600a83168473162c2b44015802a0a8c6c582390f8a028c00a80ed1b1e123cb35842284731ccc051801501d235ec062859f2cfd00566c58d83047235fc17182690e661f147dc966b04ca005421042698b3e34ac05180c5001e09ac134900302a909a62cf8d2b1b0608e46bf837301460314057800f18f20d6c37182691b26143434e8069201635f401a83151e9e470c6c4426985c6167c69580a3093609a40e38d7b23ba597425a800922061e52134c0a3018a126211cc00f04d608e4b2b81548473362c0af80a3018a167c695903f02be360c05180c50b3e34ac00787c51b0a20ac13f80ef2a8a35f46c6900904d217942119303093a36246cb93dd047218946c04373801e09ac0ae96731b1659ac1b98d8305c6167c6958d8b001e09ac0ae8157214a028c062841e86e7003c135815d06e628bc6c343739b16003c135815d02ae42941ad85391afe59ac05180c50b3e34ac17780e91af607141b94539801e09acb2b815c887b14745b040a38146362a1b3c0352cb90c56007826b02be05541b38d848147028c054843c81470c546bf966b01460b8c2cf8d2b2d12107a21ec53900be1c8c24a843d1b191c8e05183151afe0b8cb448498887b10f46c7826b1f8e028c18a8d7f05c6167c69596892b4a365c6ca83010bd636047e887951f721f3c39984210012449a29cc43d1b1e028c18a8d7f05c6167c695968904d635dc29c85e50e46365c252841f0936364c008859b0eaa361c7a3953f0b011d561ae95a90f223ee47aa873324f2001489347238b3e34ac05183151afe0b8cb4495a48a73028c18a8d7f05c65a2429c8d97093a1d5229ccd77087a363c05183151afe0b8c2cf8d2b2d120c241358d950bd622849848f0b10c636346c980110a7236047e88fb90e6647848054539ab5e4bf431280230d164254a29443d81460c546bf82e30b3e34acb44848f2cd6107a1e2c53903550c5618a83051b2e028c1e28d8f2cb6362a1e2c31505fa36041828d9701465a242cf8d2b1b2a19ecad08d7d1fba1d9c30886130f46363439b93dd0f190c56030826b062a363c7e38d8d1b160c546c7806104d60f1482d8d92878b0c546c780611b2a125405196890b3e34ac13580c3094a365c2f382e71e160f146c2431580c2028c2cf8d2b04d6365406187931b1646cc6cb8723095612a413d8d931b1a0d6c18a9671087a551400287cf0e7a59723c9cd951b161794245859f1a56028c33f968904d646cc6cb84ab0952364c6c6902b1faa1f3c3f0873d0ea2217480585851af6057c109476785c259621e2d68703a235da051cd83014636520c1d6691af5028e15180a30bd6362a051c59f1a56060c02f8061014635fc6c58d85051235f410c803300d21ccc3e28fb904ca02ac211418385461d9c6cb859f1a5609ac178818301860f146c5849d083d060e178859f1a56122c0c1841f1b15060e2cf8d2b0306028a3b3c59f1a5609ac08482fb1b1e030c3da848b095212ac6c58d8d1b2640ac04087cd1faa3e9489a80331afa09f46bf859f1a5609ac904826721b6361a2cfd6610b3e363c07387a71af601741358d8b0ece1e4c6cb84a501860c1418083071afe36046c38fd10f1e1e8c97f967a8f27362c2cf8d8f1b2a19ecb21842710091d9e0738d9500ba09ac2f585e71afe365c1828fe88e9f0c042fe459f8b3e36543a78d8b05c6123c2f587510fc23f543c790c88ecb12a4985474f8f4e35ec2c68d908e4b123c84f47238612365c2558d93042e016c3da848b043e089c6be8d81056e485c83f831583a2074c18a426984fe35f439d87a50e661e5c00787231b0e1c946bb836d105609a40e28d7a8e4b1ccc3cb87231b0e09fc6be873b0f4a1d7c0e7826906b604fa134c0c5016609a478291131b02477497f8d7a8e4702cc13f8d7d06d209ec782821723b2360234ec0330cdb031403445e19f721f14946801523690ba62db85e08307033c6bd81832d12360c3da8d8f04d60f1402f80cf1af63fe478d8f5a814747846bb96891b061ed46c7826b078a362c05280a101460ba46c9905d00c235fc2f596792cee1092174d1e11aee0f146c580a50cda0ba421180610bd635fa336c7cb0f9e3d5439e90fd25990f16b448d8305f60bdc17a8d971afe36042f48fd10f2a1f3c8ea8d8a85d309ac06287b51b1e5a246c192811b2e030c6c584a1236a0f6c6c6426980aa3c143368d811afa01fc17580331f7d087631c82dc8343071c905410981da4a02008cd7b1a56059c05280a9015600440308d7f0212361c856835b0f25042605280a900c204164708d7e802309ac00882fb20b900466bd8d2b1b06059c05280a9021235fc0828d87079e00441ad81a10b0a3ecc1028d91000a1df439b8ff483430d6c6bd8d2b0152122c135857f043a14ac8e48d7920025892008cd2b0022059c80941059af634ac00881a1020a08769778d8d092a362a082d1c9020a35e20d0c26b1e35042641c92b906b63f2a082c0a925f614ac800884280230c141838d7f2572361a007c0271b1606846bc800f0916126c24a848f1b2636346c7854108a2130c977400f834235e40828d7705d2) (ReplayFast.packedGroup 6 0x45527efc5550b41201636388049fbb0c0c78283a09fa33f44628865518ad3f46326864f189d3f2e62a8c5b0c9631627e2d5f51ab93f062d986550be13efe2048e8297ab2f5429089849f7b18bc3148fb3860219ca7d8d5e90d3d3e9e2ac85029f4b0e2c1c3812c9d473a8c7524fa18a2e03e48724f9f8db6521a7c9c2b1045d3c867108def02ce354a181c30304f53c2e1818ef583be0f2a778c2311fdd0ba631a82e89d2b138c8ae4e4780760fdcac180889bd7148c7c44d979dd243026cac48f23c51a360e182008d131a3434487089b2705bc7694d9182de42ba6c7c16d2a31363635e833b067210047414d8b821e044c4f84d898ad2171c7bd801d0251361e38a95fe9b0b1024ad94d83876a0ebc53f4d81803a00940954d7f8166509a22cc4890aa611642404d7d8c9a52026bdc49b0b1210744598524814b1f1c39a841d014a019a3acc0f50eb135e624b91d29aef59742478dea9aab44c4aa24d2b84de537263cc3ef1c8d30ae07f93ca9847418ca7e83a097a70954a724bc98092422a517c0fb03aa06aa4eac0dd12d3012404c496789d613a479448e9947e083c71c48e18d9253a436048a18dbe09dc7c9814b0d7e145a431c6372241216e3058f1890a71c5498b484b8c720ab416d484989621a0241cc8170f52498c2e7482b8c7a1c6479048058e3246723eac63f04924f1a3dad52d2376456420091ec8f67051c19b93a88f4f197447947938cc2433a3c8d4e906ad1e3691885de8ecf0fbc2e647558b6a51621c4c70109110d56197838902420d52391c32f0712458a34ec2770bf901160278045032919b6190863f212d167e12390b88ad3009c00f81288a7314e4088811313a914e650d810f15c5107e20f85210a462f2225ac4a11f4d126699995f08907129c8fe441f883e302a210c4c30429107e28f8bd28787157c604436f86de260a1b9c02708a10dbe1b7931912d10dbe28e8966862f34e4b174315880e31f2151c3912a5d09ae3ad811884d33a4c1ae8e0884cf18e4aec82d70c924922132c1e70b01094e31c81f7855a18ba0c1c127287e45d209dc44721c50416129812706ad02ae38086ff08fe3f6424340a383aa003ca85402d8c86092c95140158922074c3e84011860e471a007c0fb0355003617d8ef48017035c87940058cd619cc254862e8007002c6bf9685001a0d6c0058d7f002a35dc2cf8d2b000a35ec0b380030156028c0628d8301de0b9c1708d971b02362c78292df0bca17dc6c68d552532591a006c0151aee167c69580051af6059c00180a3018a00346c182e105ca36046c3900b073a1ccc8358d78801b000c00a8d7701460034b228d80801b00346c3800b1afe00546bb859f1a5600146bd8167014603141ce8d792b4e40c2006c0a301da363c0058d7f002a35dc2cf8d2b000a35ec0b380030156029c06295a700ce1cccb1091368017361400182ef1b0e0bc46cb80a3015e411c6c780151aee167c69580051af6059c05580a7018a002c6be803320121ce439e877f0fca00348568d930b1621749478fcc801b000c6ca80151aee167c69580051af6059c05180c5001635f480487331f7202ac1ad82671b15002e00182e30512360a002c003014603a46c182e51b0e0b846c082e31afe02ac00296810e65001605180e91b06000c1718d7f2cce59f2001c0031b1600546bb80a30b3e123c24e849b1b1e47746cb80111b25000e132800503061ccc3cb80151aee07246bc8003001635fc082800d1b060e746c0967d04364762002c003001635fc082800d1b0600546bb80a3018a167c69580551f7e00b4002803500663f046c48d7d06b6003a005c0150b3e34ac8f0813b1b06000c00a8d770146167c6958105001607240e881c31af2364c6bd91dd03061ccc7dc8d8b2c96365c856835b1f3e308a0c1c0a3018a167c965400b8016028a09dc003001a041603f807d2ca5003600a8d77014603a46bd81c3001703142cf8d2b00aa4042001c0151aee028c062859f1a56361c0e780031b0603a46bd8167020a216c001c0a3018a167c6958055002a35dc6c381cf00063f5c3c787d10e66002c6bf835d0969002e09d80151aee361c0e7859f1a56015405180c500061f44399800b1b12003401680331afa003e10f80a3016602bc2cf8d2b001e09ec2f28dbf1b1a3c2c6c5400d802a35dc6c381cf0b3e34ac02a80a3018a000c3e88733062d002e2cf8d2b006a060a001c13b1b0e00546bb80a3015e003c03f8081000600346c08d8d001635f411095591b12060c3998fb903ee56846bf4183814603142cf8d2b001e09ac1b3806723ba060a005c0a31b0e002c6bd91dd0b3e34ac00180c51b2a19fc034873b0f4a40d2005c59f1a56002c00a8d77014603140b390090e661d7c421413b9b0e09a46bf82a3062a3624007807f1b02089c0408d8d014602bcaac8d7d00160d6c00a8d77039e03142cf8d2b23c204ea18bc59f1a5619b4051413b82763ebc80443158546002c001835b002a35dc0e780a3018a167c69583151b0603a46bd8167243e019a18ac2a300160d6c00a8d77039e028c2cf8d2b062a47746bd8167078604ea18ac30906b600546bb80a30b3e12b407783150ebe04ec0af83170e7a1f946ca87510b0a083a18bc59f06ce34aa18ac59f1a561ccc1b342a386b600546bb81cf014603142cf8d2b00aa1f4439983150546)))) (q (q (ReplayFast.packedGroup 6 0x48dc2728a3290cf13a401544218c8a1082428c1d9042120ee249867d096d1e662d581db0b410dce375884f105a3ffc15b861686371b3c3258af704ce55cc7ff88550f321cac06c868084cf1b3c532408fa6f60ab4998831b04a6023c0588a61067e099c19091e725d245ec22284f684cf4dec156831b119220ec129863926ea0014133892f139d023e9bd831b119220ec1b9862104a60ab499883cb01860e841d2833f011e06aa41dc6690cc220ec9ba431b86e64dec15686390d7a16f41d08a6110760f2c9ba8307063618b442891e722321c5434d4373a6f60ab431c9331066e2adc1d083c706e64ba442580df018618842e185bd10764dd43c988670c59188612984a911910dce9bd82ad066e0e841e38ab70c724cc43108253119212a4061837326ea0014905824b139d0dce9bd82ad26620c8c8f38093011e0dca310c23126f60ab419b83a1076e4ebc31c85b70b7a273c4e8883b0da64dd4310862d0c921c3c43288172352181ca0f93ba8c4316f441d93750c42507c428c9d1277620ec9ba937b055a18e4998862d1bfa23244e786bd0b860e84530885113820f1c7788867855a18e4974832308821134a54801b23d52146303835b2ae608c4974831b079520ee33b89d110ce21444e8883b0c9e4eba41dd37b055a1af41d083b70b6e273c4e8883b0d060c249748231102a4eba41dc3b710763c4c90193ae90cf4dec302921290a3270c9bd8253119212a432489d126ea24bc4e788510d0620f440b9329046214649744851a6f6094c998830923ce4ba402582311fde4eec8fe91ed089e4fd2133d37b13860ab42de88f30c924ebc905833713824f141de86d510d21cac42892e904ce0c243058685277647b4a57813b139a12c489f485193864dec47993af0c92482c19b89c1278a219c42886d5067e16f4998921f0c16483a90fc9c326f64cc4375920fa2f64eec22791eca4174dec47993af0c9216f415683a123fa0edc42d93ba925f4dec12592e910960ba406f892ea3db4dec8fe86b90d7e47b44648253055a483c1d290ad060e482a909d143139d482e1d783ab25d6482a907c3af07560cfc35c86bf26564ec4905c515139147f68f688c9055a0e845309028a3db1b0c12982ad287a1b7419b8ab728523c448af513fa7fe0eac89f51eb8fb602fc228408f863e479c04792e9015e113c8bd93f50352457a1b9c0b5016202cc1b987da841301cc10480ee9ae30b3cae44d599ab2356c33e8d709ab319e433d8d589f5b05ac7d651e7855a41da45ac4a9116941860d484eb021540e603e90388343123406b81a120c1478e06395a4a3c3170c2e281228c2b117430a50dd8d8e437278acf0f1e2a4f128a3c821228e5022765cecb1ca6161c77c51dd80ba010cae84ecb8b123be2099c1a50aee04ca759c0470835398627185149baf3b2c7598e7c9bab000c6ea82bb1bad18c62e1844f0c612cf603c80e322092cce29c8919022a24ea4a2cb33128a148459e4da398aa316c3028c4c857b368c15c82bd1cc12aa69fa9192954b0eb4a704aa1954a2aa43028aa0a0bb0ff482e4fd19eae40da731c07f05c23f5a3cacec51cc63abc3ca8e789f973f447e550459de64114aa251d98e32155c264869f090a037c812461987de18643b35025890a409423f51d58ad24c928e9c4a925094556155822ea0cb13848aa433b86764192388c6d30abe1c428e4c14b071645c28e3c51d245d46ce1eb8d76a34b12a4228519d84960c84a1a918316fa0b728c5c57329ad34b60b48d2c92eb27644ba8a1f021e2b9a010c027003e04c200cc019004201748c54fbb9f761df272ad4e71ca9462e0988194a2f708ec124802a8e8b06cc3a24fbb8ec640da72ac6e31f76589a572c4db233525ce0889198927b24f492e8111021e2b9249ec9731236045449e4e319ba235346f44e2b9c6238ac33d8e549c6319fc33c8e30987730ec28f8bf68b2316449935155812a04a2175c2ef05d639aa89fc3b313dd415618c9054a0231f2416a498da0222e3c51c81f3131944de4c7895903f22462898cf0504f60c146fe512f820657ca896c3b5147928b654b83b514592cfe36886cd167d048e08e8123005541060e090409fd315447f44fc18da63f026c7c1c11b1d44a624d8422a24b035c97b51218d8e583288fc07f2b8143be0ed90eea23303849aa474583961d12779c4951de53d7e22e8f5ea22f19149ce4df18c8a37c2889c0ed00193d860be8f60a2070894ac3510181a2570a87ec02f2b4543ce250918a9c9712a472550db82ca553a867c1ad2a8143260309546a14b15448aa50698c6a41a284fc6332249424e02e9530a11f0ceca77508b89564b0a83fc0d122693f0e0b98fc2a0df006c847506b82ca541a82ec55329ed416e36494f8a0af1b34a685053ac620a62826c0dd0f91411e06e80989f0f013c7c350418192578a81bc1c92b3140d615d959aa063013c094479584324a343ca87cf23a940be24e8422878b078407d83c49e9b15047a6502b860218948a550278d6e4c1a811c5550e2e1682458c7191161404e88b9380a02340440fa81fb13f940469ef8956a0170fbc28e917a87a30f449be4591a34a1642804c645073e4fc49fa5007872a3d02801c123081e141a800c3ff0a053ffe8f586ea9ee312ac33846858e1e3dc43424ffb8dbe136c2884ff98222479a7f4d19127ba) (ReplayFast.packedGroup 6 0x55da351c60b116d1a8635287668b9b0fbc80586a10d4620742e648d9a28a4d4a46bc72b2baa1a0a46ac63f1b0d234621b918889db009427648b7a28a4e62048c0192af606a48ae84470c660e746cb862d1e8e132c04892c691570ab47f98252914f543c06f8326914b0e447a9489f913e0e74abd489f8c6e111c09d862d0b7a431a44cd15d0d76154c223813b073a152244bc01910ce54e40154889910a1b02443c33f066204a2442c0191dd1220e08d8881803252da43fc553212121f600c823d2946170c519487b824a45f243cc1d5041521d600c961900563c24439c4031f4d21be4ea8129025a03fc3d8486d8e32503241fc0f902ad2036a7681568c0300d48d945a985e2478a2b0c3d707ed0e3e09c81d3245107f61ab86bf25f102ee2a89178817352b435b92f8816f192ca2d406181ee008a02fc48f083901763048872804714ac0cf40198046006403085fd017602e486185a90dbe239405c80610bfa02ec86186df11c61b7c37080610bfa19240fe805d00be239c43e88ed085e235c42d840d11bd017e36f86e100be239a057c24f2619017e03085fd0c9221e478a88b68047158443c83af113d00662b081fd0032017443a802311fa22242178431246254d4437868f27ba02ba011d231071e15840fe80bb00c2017c02e8023086212b4262883f10de17f4229868f015e203491b887c815f02dc0fe80af04260e3c2b0887903f621b4291851f0c0121b602e8d3f1a9239347278e2d092a4c2241fc87903fa220447d852303f64b5c6f545618ac221d400c456190f6158447b946b00ba10c4256842f07d216bc2f28061107e458414a483f86120c8447f886d107e1a1a43dc56110f2017c43d88e520765734455487b90f60174218842f081202bc05d84d323be21e400c8393255d21ee02e842f081a158400c923110ea02dc0fe80af04260e3c43c8061110e236c0fd851f114d21d61c9933090e33b6c74385eb1d9d1586367889710ea221430486eb10aa1cac02e8431095a15849e088f88ac3225c3678875110a21e430486eb10aa1cac02e8431095a3c1c438805d10f21b3c30486eb10aa1cac21884ad1e0e02e4057806110f60c9c14a824f0ac121ee02e842f081a179405d80b900be450cae6866f2076235c47848718c1207f4030805d10fe21c48a1824b11060a54184887290eb21d444b86cf03fa0174452887f086248c420684ad071e21ec28e8f6f113221f2452c1fd10f202dc0579231071e084c29181fb114a34fa453ce25114b39342f58e58910b07f405d80af00ba221447a842f08620fa4206840911b2134c29086ed109e1fa497088eb11c615ac8f948998aba47ca44bc05d296610ba43ac05d085d21ce367864b1ffd21be03092dc90db182c30288fa901b1aec35b80610bfd15861d588a68143028403341fd80320e4499841ef8a3a489c9c14019a51a00640fe8878803321e400c81ef075e225a0f7c8d123f900667e2887900320ebc4524019a51a21e4030805f003207bc1db837b10ea0ef444441fd875e21ba0f7c87d00be47cc81d855d11124af4953936f11aa220200cc1ef071e13bc0fe91fd0032017402f819710f202dc02f83af1132144c198856b145e464a0fec87924f24b420f7d337251a07bc0fe81eb251e017c030953b204e21cc82d887c83fb14742c280b7015e15841098e3883df07bc0fe8561a5a6147402f851323fa1574086880c83fb07bc28e858510f24a3405b80af00c2017c02e886d042621d46f08e351c4235143688f0f06ba1bdc42c849b03a21ee495683d283df147443c9337251a07ac0fe81ef251e21cc43a8f0f109e21343f48f130f561584086950a8ac34a3443a8879017202dc02e84f90d5222241e59327278a15841de8f6b1aba0bc43a58ea0a51f017c02e819691ab182446a88848033017c00c4d4f8e32353a46bc52111ad4a360af80b7015e082c02f805d062d4a0e35f83529f8b4a847e2528184623d4a7e2c879017202dc057806100be01741e586fb2ad20e3c45b928110fa084c0fd8f211f8a0d746f05281aad202dc057805d202516a605d80b900c21b642d4527980c2519a931c4ad23d1458612393309e031a3c2184d4f8c7e4582478c0611e01235602e851d086213341c748cd8b5e513a463c63b081a3cc243cc87911a922f6325868090c7218c35d915c90f321e446688bd00be47cc81d855d1a9e231c47848cd90f2233445e4d57806a5a0a468c1252661233602f91f32076157446391df11a1231e95e9371118d22ee2d786050b9921e646688bd230e23443669231071e355c25691f30aba4cc47b7851d0a4622ec43c812525a949767c08396a46313346ab521f8aaa45a2909c2b1074d483e156915f074a1af419b81e720522322536c4dd1e2126ee4dd83b314d9482e1cf86c0a3fb017402f81948c2b192c30a8680a3db1b1ca6a84ff1f0d20de22f8836a3d74afc0ce4aeb8e061bf434a4ae995d22baa77dc6fd0e0a168272dce5b0b1a3bea88cc0850005190632092a28a7b14f425395049c2b5a2c09e41a18b160682708ce3b1b6206bc70a4da59c5e36940d78e109c0b1b8c28b903b0d7e107a570c48d08be12cc570808a9beb155428545099e12142220fd38b2a410dbe20f836e9bd337a470283cf1be93bc627a8d7a94cb048c28343fb89ea00f41fd4a338d82219e2758866925f)) (q (ReplayFast.packedGroup 6 0x7e44c54be989ee0b6258bc4cb097a030a57fc0b5017e08424cdcf7b29a918767cc863d133647620a0d28b0c3a05043368a9f82864a8a540d5e7179529265e6852112f926d61d58a629337192493749879ef6537a0a0d28b02821bda49ad17d23fe46420a0c14125160eac9a6859f02870ebc1d689b48283050c0a0928b12a6148c10789f903ea2dd44fc90d516ae0ecc56483870b3e3d4c540824d010a027c6cf47fb86424ba20a1c1410716050c9458f7f23e5050e0a0928b028647f237bcb8b075e28d22b1cb9f075e29220a0d28b02822dd49458367875e28920a0d28b0c3a0cdc0a08c3317162f64984898907562bfc36483871ea6542c2cf824d047a0434b1b841f233239546104141a5164c940a09635162d05069928337153e1b3c945861d264e05044cd8be907561bb4587884f0d920e1c7a9859f0fd2093411e96371492581420f8e55184d05069939325153e1b3c94583ab265a0cdc1ad87fb03f61bb437b884f10ae158c3f4876b102216549a683872a160434b1b817502f24e0c07881411f5e0d9a3fdc3370c3a24d436483871ea6167c3fd824d047a58dc4c38e55083d4cb61d78a14a64f4c9419b928b0c3a2e7c5b2939315921b241c38f530b3e093411e87fb083e2e04b1b8e55866e1b8c01381a902a23b6c72a83a707020f249788f7928254c96984861ca633262458bc51d12d52a7e9458b17153d4c5e433854ca5174a2c3038b1707560eb41d793bf0b3e26da985c3af144d4c261c580792bda1b8c3d99307a5e23e02945c607162e27ec3038b1707662b2c2cf8a83876a2a0a0a1c12502860ffc945530592d20b7297fc6bb0a894bee33185f8a5ef1c647ef406f80de103c21751b98e0e46e2979c3ff07cd4bc626084d101854b4e9698698a5d7151438286c0a5bf1c0423f52d985520b5a96bc3c70792030a96acb8b2b722e02969d04f0be94b46a86930491fb4ae447e5267824e499a965c55925861414281840302454b0e2ac84df11be048c20a850aa57f16040f0854a9f331c6431e8f98a57356d42824fb18e3218f426488b11f6243fa845c6cd0abe3dba837c7070e021a5a58bc61d20de09dc34e92b9261e199458b85772ada030a2bbc5730aee422a58bc69d0cca50ac35d827725722c5ca6b8e8701863ffc03884d1052a014c21652bd8362151295cc6630bf94abe8788196a553524c061506fa6ee4aa48378ac2a55b0ebc48652a9a6ee41bc9b552a393f20ed4540524b898a1a62551c1e70185187630e924b0c16181c5d1860b0c0e0eaca61859f075a2a8a950c60b26ea182c9cf4f0d876627fa450c38b1141187630e924b0c164a849518f0d15e14a8e1d992a1a496182c515529587562e8a92fc3af17213c362cf8f0ca497492c92f528f871601e4aba8207251e09cca33528f91c63e02925c609249648a4947529182a23812947d24b0c122902925d2270c3b1b8c13b94a128561a74a2685bd2a4618740158f7100e20bec2178053052946ce2b5942e82870e2c03c91b306aa050c925802aa51b0ff423f524b8236492a93cc3af1735499e08f802aa4bf2e6c1d78a44953f29041d98b090b3e2a7a918c60924530ebc5cb5227944a48061d78b74a3ff0ffc09151fda3c227e28f9c3ab269d47b613b86e1065e0e1c1c08ad103c6055c07c8f8ea0df0e1c83751e3a84627e254fc3b5153d47861d783b3159141be7a9824d0b3e0cdc3708277070241bc7f99442a3ab05446a4414380f20d540a151cd81f20e020a1d1b3028600aa8e1d08f2a0546ce137823d052d0d561268354912730ac449518989ca3f1a6bec84d1e26213c4168d7d28de465a8bdc0fb025502ae22280aaa2f307d4b045161a99a1a027fcc5211ff13eae1f791f482c305847d5515983ce464a89ec3e915c939862b58e60a1ff1c6426485570b5542f622786289c87193446b46678cce19a40614e01806642f26b4ce011ad2059c72150d7a3aa514a863d3b10709430e26d8fc69e6f237c2824da5861e369275bc0b31e6d3ab60eb815a9d5702d405f820a9b5714b48224da99d5a36ac22f845d1b5136ae75584631b553ab66d68eb708c23ab2836c2712525416e6c08356803300648f64509803214223ecc0190fb1416600c93629c0b00647024a33803228ca433c01910cd107e00c841e94cb0064532492f803224ba82ac01923c13e1e00c8f86a08700648bd500b80324152091c0190245395600c8e54955300645544fb180323ec2804c01920113ffe00c905897a700645e94d8d803236323c8c0190f21259e00c8966890700642414c2b803230aa7f9c01925e13f1e00c94a691c30064470479380321e4a7e2c0191f8d3d1e00c91c29e530064aac410980320422008c01900213c6e00c95dc9e13006487f4f078032576a774c01929e53b6e00c956e9dab00648ac4ecf80324e1a1b0c01906c13a1e00c949e9c9f0064a0a47ad80321eb26f5c0192acd1ed600c87b49b7f00646df4de18032499a6cbc01929d1361e00c94e69a930064a514d3f80324fd247fc0191da923f600c906c8803006420048fb8032497a47cc019208523de00c91fe91eb00648e648f180324802191c019064523b600c913c91d700647a348e78032435a472c0191e51030e00c80c291c7006478d402b803200aa46fc0191e11236e364882a914b08c445248b786620e448cf481d86d6) (q (ReplayFast.packedGroup 6 0x29f431f8321251e2e0c15280c3053a4954336807905463a1c96a82490d26192461393af02822cfc376884d1e26213c41687310aba06c497b8b1129024e8a97bc1a7262d1a4e96a8a7d1d0e18fc190928f17060a94061866d00f20a8c34c906f0d26309c0a093af167e1bb44278817208649041db84530a9208c49b79349227e4e8c5748e0d17fa4d7a349c5bf004217e42fe95f90d6e09fc74e86932a014b5653e863f064201e463d82dc984f10f461393488a93069c94e85490d7e3a7294ec1a70a9519d6a7e867520c6490405e83a5074206ac82e9008a51f01e4937c4c508613a1e03c82a30cda0c8431f8f81098a48f463d90712c2e1f5416e869304fe3a1a92ac01d047654da920c0270036393c47f82a50346030a273c33f09ce053c0d1810aa43f052474e8512980f181c4bd4b3b8d9e2cea5ffcbff0abe301a8ddc4990c0e41ea8d9d3dd085d29f653e863b26f646763da91bb229946665b3852112a929f653e8a830c0e2a7a8cbd2892925453619f914c951726fc545514d849e2b3407d917495072a0c4db83ad13f52a0e1d78a8293cb2ca41d789e4a26706a4a465061867e4182861c331235d41eeb1a9318a0b7103c1ff8d96a0671b7c26d8fa122c915be2b78ffe9f7f009c27290e49f2b1afc19a90e49e4f17f434c827525e13bde0f381e30a2529f69bd960314f926fe1d789be9517280c1da8a8a9c0b0ebc7df4a7da6f6050453e8f951dee381479389f31f7f0eb44d74f9594fa4dec0a08ef707223e5450189bf875a26fa7cac3310d923efc1d689a7120226cc1de852326de157c4d78f9513613efe1988f0b13e53e5636f84e32432069ca4e83a127c6529253ed37b028229f41da83af1dee38147938a7a9c0b0e4419884cd25ee487c7028e9d1d560d3c7ff9193041629b4969807705293c9e2668431085211d47d8828720e23a1a53ed37b0d9205041da8d83075e29cc54583311dee0e4448f8f270a4607d442b88111f2a45fc2ae8a7d14f6138c36f851b27e64862785c6df289a2b349f992372236144a77bcef50cca09d42fe4ef586623d4c7488ef51ecd3a461988f5322960e8272ac33320b538168be84cd243e4bdc97c923520f61adc35d92fa97e74bc434c4bed8dbe4a725f4c4c5080e10a259dc6d116752f2631f83211caa4cf25c3c63f23392e0e5f482d68e5f0e8478583a686bf1cbc1af4b438d8e430a588cf1722664b541de8bfd16852c0e091916495fb01440954641849e190257cc3bd232d2bc60968002868b0d149c24aefa29a3d9c0ef949c95c70ef49b94ad785ba2f2434f4ad581d64162555cd4922e9224e1c886c906623d4ca85823d049a046c7f988928af707942bd4aa79d56168a4ddc0b5064d177e7488294882f535409543e3893218245ee414182820f8c2ef840d1276201ca1689bb02820f8c2068807082e177c49d93fc900f093c2dc45df87c605042ef8609081a24eca168806926f237c28143e3828242d45538609126e0f8c7df8aee954f050485a841707c624dc578493b8c864cf249bc5df07c60eac3048141285a2dda3f5cb6b075e286a2efc3ab0766105c4ff445590ce15121f1c417028250b48cc866b1c0a1fac2ef893b0c1224dc553852124de42d48d993a3162a2b5457c864d086e3bdc22a83e2954f0504a1685df1276182485a8ade926f42d449b493b8282105c2ef87eb23323814a16866b216a4e8c5888ae3163624ec9c8852124de46cc56b92411dee15741f1c45707c649522efc7eb02823814a1685df0c120eac4aa91b317062e9c36693c916cd177e7028417075625642ef852116d5177e20b8141233238141d5942d07622e8c4ac86cf0dda213c426882d1e26177c5fc8bf30fdb0cdc8d745df8d9e1bb44268f13109e20b43f481131ac621ac1f482310bc6177c32186bd155646bc55347eb8282105ca1687eb049e092c3f693fd1377182453147ed82821fac125824f082e50b44dd8609100d1fae0a0942d251e1fac30487ed2172298c32195230f691fb60a0942d0fd6182470284990756201c32185e307d225545b38d630fda215c7c48ba6900f0ec440347eb882e38145ee90b9082e05046c29199251e1af470290330c86178c3da83e902a22e1c5718b0316364c2457e8ad70fd52e1e0a090330c861ed40a885e307d2105c94786bd1c0a50b41d5930917da1b3c376884f0fd22dac9708b86a61304b48305033882e2a1a5eed03317ba148c4b84ad795ae4e8c21b8afc93770ec44dd4bed96222fb46298c29279a2672947c141217257349bd51998dc61b1431a930d20d246648dd83371e8d38160a581410d8a4a3c128823f1c094a3e0a5838b0dc64a3c03c829b032e03a43d98210a5474a54588528b84a208fc015526f8812130c214486b8dda213c3f487a910d60d1a3c6c4e702a2145a2dcc5df0f1a16e42dd9266a3ff02cc06084d297a7499c5e951d982464be214dc07907160a6a8ccc6c50b6e537a20bcfbf0282105c31d9199267a0c848a18e5584960b745be8e54a33305049bd90b5849e42e27dfd42d02813ebe53e83b513e93e6632f92849cab1f2406f93bc9b3f051c1e4837a8d2713442138199032a3adc3494c278a3a11661d78a22887b10f45b944178c7610249dc8fbf1b0a131483485b9267a105c613863b0902116424484a90e02572a613c09712de4ef24c5d0b503e6) (ReplayFast.packedGroup 6 0x38342b9cf450ae6464a1e9c60907c61bb442788570fd2204427e8bdb12da2ed48bc8a1684a3093c72a802d04a2453409541ef8f7201bc0f78c0f075e39920f7c14103de01bc3dc835f10621b241e98247095e39548ba84e520512166a4e83a08f731824305806f0f7248a473247b986be1b240f78141153e091c45b9175095e395491384e58dbe1392257c24722ea0cc42aa810524a219c42818ff307fe499c1dcc2711dad07be0f783b907db01bc0a09274877307bc0a0860b13c60ebc59341ef83de0ee41af806f07a722dc41843b986be07bc30588b7153d07be0f783b907a6181c0378a4d075e2e8a1e9c06f077207bc93c8e64877307bc1dc43bba76e2b6a1dcc06f1cca1824305922883df0d7c0378fe9041e1b441dc883117ba40041239175021a1bb442788570fd21dac40883d3123227fc50d8a4503f60eec0f743d3875e2dac4ac8b9b270607d41ddc3f30b960fb42ca81791aee386a1dcc6d10c161bdc83d86ed109e215c42c87e90ed620443dc906d142a244c44e89f903f6050c2ca8247095e19fc8ba83d3021a0ee41dd81791aae4e0a836c60b075e2d944a99351022216540bc931327053fa603781411fd240a43058a250c164802814cb7b075e28aa800d25f14753fa636f84db1f2a3e841ab82471e153e262aa903289cb3e8435d84e5185647747934f158c9a3c526f5c2451ca922066f5802511013d4609292349897093c199839106a13116625860718a530fe6228c3f18960cd632a8f1486671af41998335080251a2168c2d1235930562068806981f2e6c3038ba2954f15ac8888fe9154e114a579cc0f0c0e30524cbcaf3132d3c9e028842e9dcf065c61395f291070e44441950a8eab09643aa4467836e119a732ce650c1256fa76bc2a9045d19c633888de84a309443aa4ebb89c615ac9a14e8797a214844c0435f9d0e1824716835f005a4dea743c06f26ea01bc9cf4e65949a181c5224e51875e278a726c40d12750d7e037835e9c5b4efc708c3b31ea138369858b76984f066407c819695d31adc35d940494fb1adca2688de8ce30aa4836435fa5422c420a7c4a50ce101be0a08a7d029e01bc1af83211b86177c2628e2d20e9243e206943486bf29f403786e7028218fc0a7832106be1a7c34c8e0d0d26092411d88df25121c0449a8f7b15d22e0c83180bf2052243a574c6c721aa101c37294d50a11243e01386c7067e23fc36080fb22ca1b921afca7d0c7e01bc19084c506be1344260906317050d7e53e84c500de2f242688321029e1b1c31f81410dce41bc34992551706092446f89351e0a14141af8f7b072e535414c90fb0dc923a60ef902880df053c5f48a7d00de0c840a7863f11d2091c6e18331020a494416e82a9005644741ff842c91d329f4190806f0d32198c324863f0d3e1c04a8f866d029e0504373890f049208ec46f835f072e40cc49a833f25a60a6403b802708a60cfc10780c309ee49040d18e9d076e4af44748ae91dae148c9af4ae99e2e4eba49ac8df06be04a401583ff0a110d7e1af8504921f49749ac435fa002048a037ca7d09a20c840a7863f00de091c19881052a6d01be0a086e7029e29f431f84d106424954037824909822e0c49a88fb054a43c497881e7036239341cb839d1ad60edc46f84f70cda0d7c61388e90a46288c1d78b7291d325dc7088ebb1212243c21b891686bf1b9c1cb866d06420d7c3248f1711d10d7e373839720de4e24819829904ba4ebc59f936f15d20d7c1d594f49c9b237c99f811d02463fcc97949358492237c92090431fe60ffc1f39465126a454c05d406f864218fc0a086e726b20b741cb806f013138b634c8e6520c538965fe8c049c1b0c8431f802d04961a4a6b8c607161d21ae564860715951f5636886cf168d1a4eae486759e0a0b5a1a1c0f72bbd053eab686750282053c05f80c114fa18fc26083cb06420d0c73286990e0211fc242866307fa102c34983211b86091c3c88d971e0a0a4c1c8812b01f60e8a349c4c114fa0c8434c8663028202fc06083cb0dce393c7828d708ceb29f40a784c105463e04349414f94fa0a8c0a745df864218fc2ef8dc2854700b488b8bc8829f29f433686e705461a4c262867523760dbc214951f0dbe0ff420580c3289a00ac0a788288ceb29f419082a30d26131434c864906861bf4336820f0c7e19d46e1824720c60c0416e85e5018602540df833122ea04ac74e80fb004e03fc92096630bea0edc78b8a3f1cae38b47288e251c9a3b9c89480d9252d19d653e832105461a4c26286990c7e19d41518a7d06421a4c26286990c920d0c380886b047609243ea93ae90d70a8c0a08a7d0dce0e5c1908693098a1a6432483430e0219b431f95c905ba09c404a88e90fab131431f8f170e620edc2ae924103624a34015469394fa19b43ea91bb064218fc0a08b830d26177e78282470bbd1f5653e866d064218fc373886b06de1b7c92a8b83184e1ac435d84e51d9e01c463d87d4984f1b7c9a1851703ca1f64793486b94fa0c8431f86930662091c98283568d2729f437383210c7e05041cb935904624ebc3668f89109e205c9a4913f2746383456e91e110d6273a151ca7d0cda1b9c190863f028201e4151928f24aa2e0c152869304f657241188c27269214749b04c2782822d3c376884f102e4d2489f93a31c1a2c468f091e28d27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc374840106650d7e5ac831b16b90cce427881724c20fa457290d508fa0c4c2ef8707109a3c4c427882d10aa0ccc72191af17450cce1078a3f1cb10c4e35c8f9484bf3c3456740b79452097c05b8311875e277a09cc3af13b902de12f92ad04be3c3c42a872b109e20b440b813900de0c441af831306e602dc7028f0f109e1fa449d833307d251f48bb40b786be0d0478788550e56208c42786d100de0d9c1f98e0d075e28ac05b89ae87e719141d78a2b144e289432588d686cf01bc1b3882d1e4616c498e914507e62ef45dd80b704ce192c926821b0bde551430ec2350f121f321b9cbd1179a16cc05b826700ba2a3414e8309048e41f498f8bb30c8618549308bca86270c4418982a30c764672189c13904be0c4c787884f00de0dcc1b3882d0b620ebc320866d0c391906511820f0c810dce1d78a25228a2812189c3af14210c460fe825e85730ebc1d689ac84bf2c8453d93ed00de1ba442a872b1046213c416825f16ee2dec2d988ef04ce192c926805d117a17bcaa280d90f9a1e9415c8310846f16cc47782670c96017445e821b06e6036418887a1046d097e12f82a307d9097e03793ed0dd2213c40b8b7704be0fa49308b7484bf1b9c0378ee51d860e5c9f686e910aa208c47783ed068219dc15a82470642370c7338e9f1e0a00fc1898e930f46097c3c3413982723db44f390051eda04e453d806f13da27924d3c3af075a269a4f6cb3b0dd2213c4268f13105a0ebc19891af13d940167b6813920030eac1d789c09edb04e45904ed79dae3d4a57dcafb155d04e609c8807881a24ec403937a827304e41f681391c093c2e1d783ad120104e67858a7b00de28a409c8f6d1fd34de45614f6d80de29ec7858a29027207f61d5936a827304e40fe4f45a35e25720fecb3b0dd22134789884f105a0cc48d78b7e8273091c59d86e9109e07f41b383af0dd2213c40b923324c200fc416914910aa208c477885710221dac4868a23172a45d4086817502f204e42ca968d1ed923be2d9865711dd07f6123881703fa0d9c093926107d2466c35f8ed7233d3c2e53d8e0c9daf091c76b4e1b9c36237a76bd19b085e237c1438e1b85524a4a5e9ca851c7128ee31f880493ff27fc0fd8a3a8833190ca8d927b0bc610645e94a85950a4fa49a88b8a96f3031c5bc48838662220a2e6c51d0b9920ee06c883a9bd7031c81a4239892208e257ec0d715f92b5e06b8ad69b2b033c6ca4361816a0d826c1c0eb21dd355e1b8912e982f016c80a405780ae54225edc49d20092de601d90ea8eb305c43ac4b5f81aa59d2005c1c7001508e60e38238967f18e4a544a499492305a57ec48f21a52b5e0e395c4950b27e448981fb146929ee2008a7980de29de37383971d8529ce1d793411399227638c84128803227445b833111065284200489d86be29cc44e90b894e713941af83311e151396364824722ea0d7c539859f1caa1392539c331020a49445a1435f86be26e670283ec9357241c1da891e9247276c1da8a7290b3360c4fb43ed94f60ed44f9435f848e0fb4373833122ea21641b7810524a219c47f987b107720d7a42cc06f07da083c42c820f129e27cc5b981f51cb121661d7890d144619060fd8e58895f298442c43ed895e190449189b923da12bc32089231c0a4fb430d855500de47d437583e9109e140c40b882d07d919064d58641095e2a7c25786c9135620ac418861b23da01bc70293ed0dd235f454549aba3da12bc4d591ed00de29dc54f85b5049e37aca349175229a2bf253bc9451c0a4fb446c8a0f94f20ed44f849ab895e26ac4dcd607153d26ae257861b00de26ac9f686e9263a213c1f48817105a466c1f6c6b707d926ae2578e04928b1d3c4f783b514ed1d3e1d689aa8c37186c54283b513f9186e1d683af137112be12386c922ea12bc31f832110561c6456b44af895e00b42cf806f048e2cfc375884d1e262514427882d22ea0cc4913874f0c8a155c2618a2923ea16c41f4842108fe025421a812b0c3603eca1d4a0b97b62ed23a7c06f0dd61d3c50591f50fd60fbc5ae474f8e9e294a505cd7d14160ebc5b786a316bd282e50788d9143d1d3e03786eb1aae282c1d78b5b11b21d3a505c06f1416236450c4a2994520ebc5bc4b5d96ba0ebc5064a5394a60ebc5d44d5794860ebc5cc4c0f8c8a024c99d4bdb8c8a025402882dd09120c249314bb58256009c07d95b122b23c1a57cc0510865298e530940a92ff0dbc7614945967e1b9c7438bd5128a25fc57c94e0936b014420d496d9fe2390c42a43d387a6466a0b1c1631c11227619786e1070e09dc1c086c902a246fc6a448818b560dba3dcc6d10dd22154395884f105a3c8c2d8864d296a4584ad6474f96d235f45b7440186620e442008f528e5b0e446cb888086bf499c1ff835e88033bd457782750e9d0fb619886c9246616c4118917524a2049c7f986c111be09c411794950bf50f4e20783ff24ce237c97c435f823e049c8c8926711be3fcc1f394650851094636f84db1f4245b2037c06f06bd07be4da934b14c501be12881ef049e0ccc1ab810d18963054037814107da20c472a86d12b9a24ec1f4840101f603e43f583d30ae63a1c9c243d38fd640045ee872d2705094630481ef049e0ccc1ab810d1b0a312c60a806f028239541288a832b9a24ec1f4840101f603e44f286d107a6) (ReplayFast.packedGroup 6 0x7c450d43678ac60c6c04f85210c2e2d9404f806f09ca19b41b391988ac7185c1af87a1075e1b4403786eb109a3c4c427882d102e0c6c2aa86170dee2b9481983e924c2158c3d18a408def0c6c30b86d100de1bdc51247a18c2e0d7c368831b0c2e01bc375884d1e26213c41688170aaa1e84572903307d249842b18b970f47416c8d747a180de2dd437bc3310b6247d4792810507d208c476b431b813e148c290831b0c2b284c1d78b628637027c291861700de0c6c1af86d10dd6213478988550e56213c41683af0dee288c2d891f521aa0cc41f48a0704a228dc2ef8615235e30f218dc09f0a46185c368806f16e60d7c5c590d50dd62134789884f105a47d41f48251171a177c18d87a28c2f185cb19871d875e0eac4814617813e14849a4871d0c2e3934368806f0dd6213c40b81fd0f0f2b941f4926123e5185e38e86170aaa58047f446178e3a01bc3688fe90c2e47f238ec09f0a464d82354c3af24b1187691f89f68c2f44f48fa45f38a9e353a27cc2a91c9d13ce0fa8a7e88d307cc4ff43f3875e24620bccb011b16253204fc09f1656027c20c806f013e05e453c8401048e0fcc321846913ca0ebc4f4914727b60172234cb29165a2084325914710aa0a74395924905ad0fce04f817914f210040378341056a0fcc5938b29165a16c436788210c964c74427885511ae20b439586450c2a2c7220cc9a712450fce377884f10aa205c411872b075e27944f189e90d9e16cc45d81f1265105e653c8401013e01bc15181790dde27941d786cf0f0e278a0bcc401054601bc5948b270d9e1e1c9354137a0022bea05bd4e31661027e05b809f026e05e4200806f0da21ba44268f1314a60ebc52592b114ad0cd61d78a4a816f027c30d809f12ae01bc36886e9109e27f49d18401026e2ea43f480b7048e0cd41af8b69022213f41f4893a866b2e844fe895700de1ba442b8811109e205c5cc8df307d20cd45b488d922ce2d6c5c285530662282c8ba433595ca2e3c4c6960921aa2d6a09bc09f026e186a0bad4b3173104de04f80b702ea05e409b866d06690e3e4cd812a866b091c72a83210c7e0b746e1806f0da21ba442b8811109e26343f483af1432245c51c917529161654086804902561574256922f1856009c07d8699146248342a6413782f210041518dc3048e05d4190806f0da2027c374885710221dac42a8823109e205c51d820f131a0ebc48b8a431496228c09b8a3882f3027c9d14175864201bc368809f0dd2213c3f480b712ae27f49d184011b860a8c5cc817516d22364b028b5b170a49dc831924a82eb0c8404f895700de1b44374884f2746091c20082a317322e846e188cb10ae20443b588551046205c51d8b8f131a083c09bc595095a16bc6f991a922ea0aa401f810d24ce05d40bc83d5026e44046bb871d0be5027e04f806f0da21ba44268f13109e20b453c840102ed027e3688335013e29e43218419071e10041d795cd1e621af41f49177021a01449c28ed50fd60fcc50b4419871e027c3218a790da20cd420095cd1e621af41f49177021a01449c28ed50fd62d9c1f9c0fb2876451a1c7c09f14f20d7e1278418866b1b4453c809f049e50d41f48e5f0d7a0a8c1af88c7066a0ae21afca79013e093ca1a83e91cbe1af415188c70da2283c19ac357021a4e12199cb330a7225c211bc06f26f60eb4418840103e226da04fc09f00de4dec200937b0da21ba44268f13109e20b40bbca8321862a2a04fc177013e29e4200823707e630fa11bca79048e100404f81770642370c31f82dd1e0a020c14e83210cee3c3c4268f13109e20b43eb82b500de19b411b8333098a083c54286991c5e389c729906305c6122caa8433397860cd45e04237846e192434c84ad08d23a4c7338fd31ddd08de9e286170b66310a04fc1771e1e21543958823056a027c368806f0b622364791931d075e0eac53b8401046e0d7c322833286bf282450681f1807e192c13388bd0bde086c30e954a82ef027c368806f06be254c46286e9109e215442688570fd2208c789876b23fa10045cb85b311de27e408884f90d522e7ca0086551f820e3c90185ef06ba126c0ba817703e2305a1afc09f0da201bc27984010f421b4446c86d10dd22134789884f105a21541af86450f461ee4a6288d68f472e8c8618bae8f431ba43c3cf23046e4c72279c09f0da201bc37383970dd2213c40b926109de04b46ed8b0109e624b47fc89c2813f027c3c387898572283a3c3c09f14f21e1c9968f0f08021b440378f23263a08dc1d787eb1e2a287a3c3c09f14f21004368806f16ca1ba44278817246649845b3823706cf0c6c5b54237909e20b442a83211b8618fc14e8f05103645041ec8e9311823bba04fca79080208dc04f8f0f109a3c4c427882d15060cc48d789be813f08dc36880b700de1ba44278817153e4354930923307d22b948b6820f024e027c1b346418c9621221b3ce591b720b240dd89a8846f0d9c11b8401016e43542ef83af148a0fce78a856286cf08dc03780b708021b44374884f102e49841f4885521aa11f42ef8707075e0cce1998f1514a2235a199ca5b066a293211bc06f0da21ba442a872b1046091c2008341016e0ccc5cb836714762e7c3358b9b0c9e08dc7344367841e2a145cb86d10dd221543958823048e0d0486a8e1d0bbe08dc5cd4333816e)) (q (ReplayFast.packedGroup 6 0x3c4c1a286c902ee0cc436f9151288216d41ef8053048a3b3a1a2c6d100de1bac4278817065b1d3c15c894302850c4609080b7013e099c7a882550da201bc50789451f56312c54f4267a6f6095604f88b70da2095403786eb109a3c4c133829f87564dd4a2f93ae84cf099c188812084cf027c45b86d104aa01bc375884f024202dc13388170f0d099e9a4913f0da21bac4278817128647ca12ccf531b7a15ac289911522e909560fe8255024244fc12c91fd005a38b4336825f00bb190c133805d053a0c247be4259a6921b440378faa84ab048405b8ae507d2027c7a8806f290a10348fe4121816e027c037812104aa1b449bd8259075e0eb44d9851d1f060ae212cd37b10b2147450784db024a55948b783e923ea2a7a12ac1fd056a0484037913f04aa0ebc1d586a90a3a4d2412c8e4d139d096636886eb109e20b440b888b0b9216c48fa923306ce0fc41f5829e84ab048430e851d2692095472691fc84ab027c03786d1048347d41f4923c824302dc36882551e1e213c4268f13068a4dec3648341105a1fe43f4809f02be01bc1d783ad0e9e26cc198824110623e0c15c88d9065a2a7c4d8863b0242138c12c8f6703523f1c0bb434583fa0954368834500de0eac354913f04820d7c9ba4345856a0954037834486cf1b448c883e9075647d49a743459e1e213c41686d1075e0eac89f8b11111616c41b3931d1e460fa401f83eb23220a7e4e58437291e0a7a196c4d7245e4b84a0384370a5e00f407a81cd23d6045a12ac09f065a312c9bd809f065a0954368806f0dd20cb4726832d005a38b489f88550e561b44037934904960d7c49d8e6707d20d145638641159d0cb604f832d06e62a7c368806f128a216479185cd0462283c092917486e707f4196d37b0da201bc19691fd06cf4d2446c913e865b0ad4368806f227e2c4498e83e923221b4498e83eb1e4600fc374884f105a16c44268367076622b45628437053e136419686aa86cf1b4498e83eb1e4600fc374884f105a16c444889c313ea203c21b84d9053d07f645b809e816f027c05b836703f904868ba810d0242046c27e8ed507990d9e45b8e04853f4524a60914105da0a7a1afc02d17910cd6204831b898a456a120c4b1048109460ba812283fb07f405b424187a247a205bc24104a202da12ac39104a902de05b82410dce4dec321802d049638b4349830900ba4de49ba40b7813e52fc05b43118e322e1a120cb7507da3fa436885b100de3c9411891751fd21b442d8806f1e4a08c4375884f048202dc04f831116f635f45bf4311821a16c403785f30622211c1948351031243fc5b08c7916a90c465b88b6084833fa405b809f024a1554282850b10f61b441f484df09aa049403786eb23ea213c4fc8b81062210549618a9f04821e42188c7f90fae2d5c21b84671e39095612a8f52816f02dc7f482519896027a05bcfe90da2027c03783110dd609444278855087a2dd45bd83ed016e19147218b7e86233fa404f806f0da2094421e86eb109e205c5ba80b724c248cc19884c507d208c41a89175031610aa128c6eb109e205c0928b7524660944118832906ad09462d88817108e498426a924483e30ecc4f84175867a0aa41d38a61001d04e60148321208618fc96c40b796aa45145b0409f816e027c4ab83af122d027e05b809f0a4204e45b483af143104e609c809f0a4602dc0ba81f115ca0fa42aa8f892c020cd493683af148507c61d78a3882eb02dc5c78f890aaa2b945d0960102e904e651480b7816e07c44a083af120902de0f8809f0a4202dc09c8b1e816f027c29181f1016e0d7c188831b04a10d7e5908b2506371554b0040b7813e148c0f8806f016e0c441288ae507d23e245a791f51ca109461d789e0816f2c845928b2715ca43547c483e907fe2c7405b8aa711a22c8a0f8c1f104a23c2c128895d03e2247c0378ff1109e21344168f13076224b419891af08022552128c09f0da2148418d806f0dd62134789884f105a09440f883ad13a60cc454a91af08022a4218dc09f0a4209440f88b6f0da201bc375884d1e26213c4168833066246bc2008b6684a309440f88f0b03e226ac128c1f1013e148c128831b06be1554b0083668637094404f852303e221642aa960107d909460f886d100de1bac4278817063609441b3c1f113710c6e04f831b0a4607c41afc3ad2c510c6e04f852303e21b4403786eb109e205c42c83ed04a32b941f49261153d07c604f861703e209441af831b06ce15cc9564367813e185c0f8825106be0c6c373857329c10d7e12881f10c2e1b2404f806f06360d7c1d786d10dd6213c40b88551226242c2d88767121219142ab889d123a390c1f9435f80de027c0f882510636185c368894d12a61bac8fa83ef1296236c4ac8d7d12b90c6e3739639075e0a8e4a6851d12a1094630b835f03e2185c03782a3255a0ebc36886eb109a3c4c427882d122647d41f48251066224548d7891c8547254c4a786d10dd647d4427884d07d220b4789825106623d144aa41f18c2e07c42b1831b013e1484368806f0dd6213c42a884d102e20b43958f1306ce139415183730ae70954321833122ea1ed4ae680fb01f215ca1b3c82d013e00b48cc8331235e2dba0f8c09f06ce1b442b1831b0a42185c1d7806f0dd62154395882306820ad450a85b123ea3c94272866d142e) (q (ReplayFast.packedGroup 6 0x9c0148331243e1d548888dbf085d19061d6962a8687068c45b83430c82068c03c8883005222dc19886c9086210bc26083dd07be19947ee86e50532487c7ff46659ea60cc4332909f0bfa3ddc57746658cba199477a46418346220c01483310c823f7445b889123fe01e414c80ed064d0c3e18795608c83068c44185bf1126009c01488b706620d34364888b09d222448ff92151dea225c227870725ee18a4889864091233e040d1459197be28745b68bfb0b222cda445c1a3110601e44498027066221ee3a287548c6313a43188629055e1c1c94e80c28e8b1d140ec8ee6902b0ebc52e47a1a66a0b5a1e9d5fb17ed0d361269206868701e47a0956910a60f4c9c0901301d610c20d1c34d03460cc47a9950b0e9e09348bd87a107463a744458331233e3d4c126950b0256211c0ec83b7017e093c8bd835f10f6532437d823120e21144556851318361ee454f89450f1220541f78ee31dba381c70b83431dbd222e198919f1ea60934a85917b1ece04ac1278719099a236c319907128f521ee7a981d90662467c12786fb0b46130c28987b90d45211e2a7938e906720c43058a9e904330945f2916714891a8e4188a9f128a1a8c3c4481f9342267cad589988f732a94ab145738ae6368a10ac4c30c6e08521b3c5470a9a1c1c1b394032cc5068e3dc81a31ea60934127824704620d34198950b22f60e8c80c881d876e203e54f8a8b1062205454147b99e82068e7a982470346100a1f8d1bb213241ea0d1c331069a3d4c126950b22f6068c1238f67074e1e8474e874f047a083c36487b91fba0fc4289836e87e3083c18b917b06be144c37291dd0c46189c1f88e788f7319749c4831683473d4c126824f048e0d34198950b0f421d3c09581a31d3a3f9420185130f711fae52c83af17591ee61b7820f1d861ee471c91390f9b07d40f98b928f73083c3dc860b17a51ee61078e391b5e384c0d789fe899318144d043d3817a1d9c829434d9ea608f4126834d06a7237c1e9434d9ea60934123823d0d921f3480c87b905160d341a9811f0e9e499c46f83ff0a0646448378755017a3a7477a85130fd50d3635f834d0992141421391b88f731ee41a986f724cd1fae442865d29b11f5ea4188588f9b3d4c126823d0f720d4c08f926711be21cc1ff91910eaa02c405f84d308511ee61a6905b09911e8e4c881f912b51e86198950b22f6464a3c8c91b075e256a3c3c0c11375100e78589aa8157100c05590dc8ecf02f405883268eab06ac8c9474fa7e642741d140a381464ec40cb474586620e8c8d880a3032d15ce62286090c16310a14fc573053d1cb633385fc8e4f238c218471f888a438a37bc3ff085d1aae29089928d4338948d34693902e4ca2320c5f50cce01dc14c461b9dfe151a30cc3df2891185e4cf8bef0a3e30da2f9cc3b134109165e38c4918a209145fb446788ce16d66b38e3d02ce37fa2b9c5730b6a18145fe8c128b6b2ffc60c45738ae61814602457397fe30e22b8c7f7183d158e5a786ea8a5f18dc002450981ee3eb20b1cddf02c635ca283ce3102da059c6e044fb9d3e386474d8ed91bbe1d146dc44e58c661a7a26cce99231200aa26acd4d1a8109a676c826929f50fc67608dfb1d5e3b1475c83f11c250ae66cb82b889934a0c283446d8af2119e4bb8ec6887b15642434437888a1cb220ace7902d637ba204d683202e031c6d643f387e617a42f58eb487e739cc2f38e7e87e317b41a14005800a18aa1f6c81d25a10fae442862a87a339646b981671c110f3606380cf1b390dce0648fb6857f39746d082bf1cd50d9e236935a86bf009c00f812a86a30cc48ba8acd00a245ea1a2c2cb288d0cd6018802f00050cb606782048637128c2d243119ab235d214fc29f18110ae693383528547192c393429f98023072133c35106a6013c79d4121881a1d5492d94450e0e0d3c090425f8c0a09162d7861884831b8c0a58e60846f207c37541fda956168a0cdc079098610aa0a1c817105a4984a3194c0816f0a8c291852116c5017602e841903fa04dc02ec0b700ba186a090c2450a1102de0fe805d2745027e35084fa80bb027c02e8c4b02410176368805d00de1bac4278143016e4dec1d7834110aa1cac4118817153e16c48fa82372465050e04f88b7024302dc02e806f0da21bac4268f13053d02de04f8121066a017404f80b700de4dec0a186d1048102de04f88b700de027c090805d0da20ebc1d589cf033647d202ec0b7013e312c02e40b7816e2a7c368809f00ba01bc120c6eb109e205c4529232816f027c45b805da6f6048405b824104be4ee402e8e2c8483027c03786d1048247f212cc4db1f4d02de9bd80b7013e0cd40904255958a05de1d989f4816f02dc090863d0da2027c037817721fe1c6426488b1040e15742b883230d3619248fe93af0e1a206c434417782ee0484368809f00de18748fe93490a3a4c740cdc3e9063505de05b90d5024302dc368809f00de048412a82671ea205dc12c831105721bac1d7874f075a20c442783311362205c3fc882d086e501c196924d03362a0c1d38f7717d9096605b812102ee0954037856b09c64d0c12c83ad137e1c7ca634259816e048404f911104ce095412c843502ee3d44037824f141e25144188a8b153e0fbc9294177824202dc04f82671ea20954368806f06221bac427884d105a) (ReplayFast.packedGroup 6 0xc64531416383460e44198834903d20e4c0b18183042a0c448ba8231047a0934146881f06a6083c1f1418383460e441988349030645d405d906107fe35220c1c4dd0306154419881a307261b241a7811f110a1b04372847d12263e4c158826d14c50c460b181a3072607a41c88331069208548ba824d047a0d4c107828d0695085619886c9023e049c3aa88851d3a298415888df0d82144c372416383460e44198834903d20e4c10a917504620a3414484170b2212bc45694990772526440f84d51afe3aac339913902220f1441884c30622058c0b581711b8116468ba824d047a068c1c8833106920e4c364854f20c221f43a286e4895f2d3c25782451cca48c44108996895f1bac20cc84f10622a7c3498a82882f083c12f881f07c71354a4c83b98fd618145414349a7e6464c0f183a284bf2a7c122cfef1505085619881e903460e441c9834f048a085412f807122f6464c74e874f0a260d24516425f9b023f7412f829486931d3c038917b23260e8c74e83b70d46144c323421583460cc41c88214848b2a2c0d1833107220914147825f91ae24141d18af922f509160d183930d921c6c1c881e9021a097ca4c88ad066236047ee834f052a01c403b878b22f6464c1d180bf1d3a0edc30c834910fe134c1228831041e1814715898b1749091610788c1048a147c8968a9c86930d242f98a9d0c2e0eb4302864f17123c0a12fcb4f07c6097c43f83b887c71bb41f186ea84bf2d3c4268f1304bd0f164a28a8315360fbc26b8ee11be50856261821522f6464c1d183a7016202fc74e88fb0b45085602880490429097e201883108321e245418f9725623eba122c245128a097c54143b988061e2429086a2869347e45418a9b26ca468491742759d3a0f148c940b792420eb405b421da96230c44688999173a07ec35041e984ea091c1988349034645d40f4821d24a2244c20b83138bfa0a1c217421d843a068c1c88275048e45d419881e900ba0e4c44684af053a017460f8313076e0e8c8bd835780e23c9a1a4c5c107710c4e02e8c1b00ba52c4a489184843b07a413a82470dbe51340d18391043a3efc18983570b22499c97a4275834609d41a4827f03d2187c39385fc8c3f452c53145918dbe3e8421780511855122602e949888ef36045668445a2f601c414a93e7120a0e8213ac1e9066209c48ba81a3072209d408f85fd082f1c9ca9293b31ee20fb68528754869b0d340b981691a750d366a3816b1bc509d68ba83311b020d44566917b00e210cc46b829484e309d47bb8a62843b48dc289903b21b212ac57441e984e2091c0d181e905060a1c63d821c83d309c412381e9261e0d5a138c2710b7a0cc489089b884e3068c1c9839103d245d414686c90b7a0cc4126823d09b20fb4138834d04fe10c426785fd0cce29843dc833103460e4c1c881e922ea0a3436485bd049a08f426c83ed04e20d34218827f0bfa187c45d434d841e0dbc69986a30f210d2e201883309a909c60d183910d9216f419881e922ea093411e84d907261ee40d183910d9216f419881e922ea093411e84d907da0a3413884c3086109c6107889c83d3068c1a7834b08ee0a1c0f4839304e2231c48988910b2217f2138c6c9080e156431b88a508fe122422282710f1507a60d18477050e0a3c03b807106960d3c08685bd07220e4c3648417025645ec36586df03d241c488e821d0bfa1cb432485910f720e8c74e83b7108e1a8c55688ad0e1e4fdc8d141e988ee01c40d183910d9216f420b86df0d6e45ec97a8287051e01dc1a783932af60d3426185fd0e5a083c1b785790c9207a44628097076e2a2c78b87f71b6e2a5a1a6c6c903460e442de847700e2105c35b917b2af61b7c365828700ee0d2c1c9842907d217f43968649118a45ec08683a31d3a3f8c2d1836f069909c61389266914b130c38d88a488ef068c1a5834f07220e4c364842f00a2231c489835f0862106c261863708ee4202489c3ff24cd231e2de88c692173a1c60d490994020ed454448ad915a2872482d0b3220d23be255858284e316f4138915491af03b48839457064d23465ce8b4b077a3132465c0c10c622afa463c2711f25231619885bd048e4ba446482ad063e298433348c1923626844ad8da5124d22ee2cc889c916f0ebc4f548b1875e2952456c3af16d91e8e4de83af1511141e3d1891a89ab141c26a8d34914b156484848a3a4ce2aaa44ecd330805042e0d2810a912706942a34891824e0d4a445c127126d207e40f894913460ef44ad487b9d8638f40b48dfe8e8b15ac44b464794923a1c5ea864f0c8d1c9e060959f2839199619382928c8f3a1c540885b17a918c606093e08c33428418393e086870d0c9cb8bea8bef17a42f38e808b23164421443f187e212622c8c4a509a601dc217434397f22fc45fa41a38686068c441807907fa10ba1a6c34d09fb4e143c4434d869a13f43f38f1315161c3c3868b411712157c9e28b44869b2f7c2c88bd70abe2fea1a1c1a306861bec03c8f531896220c45b8331069a1b2433285f7297e1b941ef842b0c323d9c32391b1255518660d1834d1ea60d0c37d86650bee1b9403c8883004e0cc4364887d10f517de0d1834d1ea60d0c3328079110622dc19886c90b7e1864217843107ba133c25f888b04ea17dc3938ef50c621d12445c5fd22260a62332c0791106)))) (q (q (ReplayFast.packedGroup 6 0x9c4345843084e318cc364918f0d3e52fc978855b0792584a051c24d110a220c140823d02c618cc19781210d92060c314927d06ea028c1d1425f9b8a00fa0c1c885217a00aa0b1c03f0242058c19789b90dc63e3c85c823d04be0a742a8818284bf048401f8163137242e411e8f8f023e0cbc93485c31145060e08f81270d9200ac1ef888a82c700fc0908163080209dc37086c90b7a423c7a994a11a91058e0b1803f02421b240c1827104be1b8c7a9950b049a0e3a12fd28104bd09c60c1803f065e04841aa8f532a1608f414e88672b7626e20c1c163007e0cbc09086c91ea608c411e824d0306097c20f95231109097e3738bd515025384ab18e87061e29220c1c03f065e1b240908f53049a08f444185c3083e26e20b1c03f065e04840c181630dc209dc20085bd024a0df2123c32f1ea608f40f48e9104e60e0a092c1251f1d02de0fd80b6848b42e401f4183807e0cbc090818302c609dc133943082c700fc0a081211ea608c40b186cf150508562d785f0830700fc0a0812106aa542c08d81830dc209dc5688ff3076e180c3248f9b1515060e090803f06aa542c7a9823d0462220c0a0832f0d92085414e85c3083e060a10ec4ab1f79085601f835502423d4c11e8867046205040c1872302960edc8b9855d10c22a2a0c1d05702c7106437441439fb211fa095c681095a050a090c387007d02ae09392670c6e02aa05bc1f3136502be32e85bd21b101c63e6821d03f628f201fc071007e04842ef80710696091c8ba80b724ce0484198803f03460e4c36490d5015e41d205bc071048e45d401f863f06420b74024831102420cc40d1839122f6464c1d180bf29fa0b52057c6e524f901c609081a3072201c409580af016d04ae1988c23018202fc46584a90956187c01283ed1ca902de0388331007e19845318623016e0cc453182b1024200fc0d183930d92060c8ba824d051a0a2446f86c10dca459437b87011146139427392f0816f068c1c980b722ea08c4090825f046902de01f863303460e441af80b711b6425c266828f136a10ca05bc1a3072608d40d18391024204ac05b83528257068c1a7803f00e20cc43308a630c4a04847828633072213140b18dcb0256120424c94b320f5058e14a869f0f16582a095cb4f021a198453186251b9612041f484fc80e300fc0d1839100e2093ca1a930d121e39541a8407183460e4c138812103460e441988349007e0e4c319886d00e208c41a7823d049a0a24159906f0d3212b479b8235169e0fc43768857102209145428595131228d46198bd912e63082038c1a3072600fc319886d06620e448ba8183062601c4147932322f604ac83784ad23260e8c07f8e9d1dee151c1b78a8b2962058c51641838242068c1c8833106920e4c0c1821486a72d3c54f8a830f12251430388d8862745d40d1839106be00fc93789b5007e18cc43681a307260e441988349046a083c54f80b708060c4c7248d6f02ce381a189c20f0806352c2e583d0856709348308d49110a42f214ecacd03d2003a10ec95b0f9a2802090c03f2c0604840d1839306620e4436482b3048e0c8431f8dc30cda0d2c8ba82dd053a012416a86490cc60c4c10e86710bea0a545f4911c843b083c02e835f06de45ec0958c1f23260e8c07f8e9d076e598c2a68571043a395c389898c86270cc41a486c90dbe136461585bf0a36499c74e87d904ea2ed47ae42d5a9261a6426289688587101caaf42b38242068c1c9827180ba08d20f4c0bd05662982090c03f034619740f48120846b1e8c1d6890883d309fc2fe4121807e19740d18e0b056245d409089130625058e70287d71ede2162090c03f0cba068c1c8917506be382c15782b1213e048414185fc824300fc198906f0d3213149788f2b1d3a4e3c1ab8896807f04840d1839303d2017401f8bad18b62d4462b8fcb18a24f142d98865105a47dca2882d4807f058c0f4805d03460e4c40a803f049e08d420685b8846b048401f8163049e45d419881e903460e441c98e5505863f742088234824300fc1279175066207a40d18391005a0484138847686970aa416a42c380ba45ec1d183a7076e0a74161936510ca20b4a0488b0858701741d78a4e846b068c1c8803f049e39548ba833103d21b24a348f310d761ad432184452431058e0f4805d03460e4c5d58163174a16cc5d88b2f0daa00fc127917506620e4411a8c151caa3f7423b42358c9a093c8ba83310c860b543da829d01f656b43ff83a282c707a402e81a3072600fc0168a8900ba058a0f4c0af007d058e1da8a00807f07a40b1805d03460e4c7e582c305aa0a7401f8c5718a231245d68b5118b61b4c571403f83460e4c0f4816305860b5414e82b500ba3f2c1a0834b0ae6316462a8c4d16a616cca4093d70dae20bc4168813103220f499485ef0be222f401f83d7043208d43c187c500bd0d2e0d1839303d2058c16182d5053a0ad4198805d1f960d2c1a983b900ba22dc36983bd26e646121dccb4d189e1b545714353988e31045a585b328be3e8cad642d5848e45d41988a6301660c6483e896905a90d2e02e8bab174a2e7459788cf11a618141a5886510d2205c416872b2652502445e94cd0d050d2e8d79365271a20b41e083bf107a22f43cf8682858701748fc848900ba47ec3208bab05862a220b1c16306230cc412382ad25d2) (ReplayFast.packedGroup 6 0x1fa49b4805d011e2b1c5608ac5047a270a1f2c3b313ed0f8e05d805d01224dea1e4c0bb00ba4dec2ab8719055a104c74b86b314c50f061588e4e8693157443143478986155c2038fdf233637d42d595d31fda1202174d5b90692493a048c44704a622ac35d8090847b14748e38531035a45fa092c2ad11e619a453140bb807e44fc05d83ab01760174047c3af011d02ee05d83b3024a181c305806f01762b3c56587a727f5049605d83b315a602ec026823100ba0ecc7f88fef1596213c42a93fb102e1cac3d388f3055a17549da86490cd20fa41f7884914c64d241e08ac68177280c366804d046202ec0378f250b624e8a05dc04d04623fbc05d860b276a27ec086c7a726f502ee02682310d9a3fc4792884f0b5a1a9435388170f5217541f483ef13860ec41a3810d13e202ec6fa916d1fe2213c3fc8a23135e094c21a924f1441013601f804d023647cc01f811b23fa0136026803f227d013601f804d07560ebc4e4804d07560ebc11e8141024a1aa41e493af0d9a136c1d583af011e4e8c19b814123ea1bac17483e910ae56f491b916d0ed60f8c38e8a73026a5222026cfe9024a18749bd823d028217349a4804d024a4e8c19b8141275e1b3417491f504ee0fa434e8ffb095615dc8c8857e824b4dec11e8141024a4e8c9d786cd23ea0fa41f78ae52691049619b884b167e457c8a792e9024a006c0ef81ab2b6e18842b6844d25fd0f8e4e689c90a4656f448143d18b7a3ba211ec05d07a244fc11e894487a300fc02e937b25d20ab4026830926920fbc9368e2d2bb21e9c9d78649276a1b34a9e43c9938e17344e243c7a23a1f2421543c58cfa55421e0c6bf23350ee62e1871e876b137c4394393894e435a1c8c03f2b910e3e01f90a8870f012443a438381ae407a1c0c04910dd0246048889f11310df62ae8eca824b037c78d404d855a2cfc02681250036007c05d83790d7a4fe48af437984a61884228409f902e027a1bace9d0b010d7ea9395b906af0edc324937e813f0fbc04f435587de17521a9d5e10839082626782088237046ca1682d486a336fc22a434b819a2b8218dc31b0b550d2632488b885d33fc4427884d2746518471642d5862200fc08d82d5053e0ba2189c4db14c90c4601f93ae861f16dc31a862f1f3237f2174cff1109e21344168f1327464ebc3f68e2c85ab0ba415c804d967e013442542d183c2030a15cc03f26f50ace28e86aa855f431c1d1429fa61a01ba138c54f0a8d099e058947084bf1c041f2424f81623912126cf1127621452123d11d208e064211ec12522e9068e7a791088307012c16840ab91c616aa039ce1f1bda059c6a8403f80e602ac01f859f070e3d0411a4121824e2d0a055c12106623d4ca85919f047a093412388670346060c12f8f67015604840d181830dc61b241988f53047a093c12f89871e8e091c2a8847c84bf0cc409081a31ea60934364823d0306107c3718247233e01cc43e81a9074e189c83c870124ca08d20c1c12103460cc48cf807304be04847a98331233e060c0d1824f046201cc11a86dd103a3d9212fd41f0469060e09081a31ea6093411e824710ce0cc4364825f03061b74a1e887d0b8606a476d83c924ca1c0430d425f82420cc48cf80730df608d2123c1212a160cc48cf8f53049a093c11e82310d920a7412381a3083e1b8c442815122e20edc0c186f5101d091e0908f530662467ca85824f0462060c0d1941f0dba091c3d9800f103a0e8a123c1211ea6060ca85823d049a0cc48cf829d04be068c37d85790dba507c1278267048e083c1408467053e2374201425f823e237c442943d007d060e0908331233e060a123c1a3065e099c1c0424595262edc0428a1c83d32f9c28f8c30830708d4039c0730b3e00fa0b1c02b185603e428a4125967e0124425407380e642d4039824f02374c3402e40738242058c039840103461b8413b955a815756ec8bd4073824200fc0b18073065e3d4c11e81e92a163d9c07d824d005602ac7bf829d048e0f1c11e919712264bc496b8449214a10b447594388157048401f816300e60cbc7a9823d03d2542c7b3824d22f601e4af6930680e70484122823d0236542c055816302360484a858245049a08f401f832f0d9201cc20f825f110a09f426280fb0d323de41d34073823601cc0b1803f0282048437386c9105625fa08dc245049a08f40b18633007e0484092825f0236237ca859267100a047c0c18a6b047a499c2e1891304e2140c837902b07cd046e090803f048a049412f950b00e6058c31981410dce046c11e8633051609c44da90711e52170c780862884e30a2c217425f849a08f419786c90dc6107c1c085c323a904960398245049a08f40b18633007e050419781210d920a0409288df2a16201415c811f041e170c93486c106f216d423681838c6615440c18897089e4a7432f8580824b091413e803f04e601cc126823d02c618cc0a0832f02421b9c364950b0236107c44280fb07460e9c1e48f7917e5046e84b897e80e701cc01f8245049a058c3198121110610dc976865f024a367c7ff811a824b09f408dc4c5212a0ff496f40a38f2618aa039c03f02420494122803f049a058c090825f0236028c4418d9f04e2197c3c98fff00e60a62138c8851b3e18cc1f58629055e112c95440a384be046c122803f02c609cc13e82810146)) (q (ReplayFast.packedGroup 6 0x2a3a136cab30c0a2ae2114c26d0452298a14fc303075101ce039838d05060a1c13f803f18f63c14b16407380e609c601f93ba84d3107c586425d8d9e233457b41ef87d210ba039c03f03de09c45878073042b0e2c05d4073807e07bc58a825d0dce09c458786cf04fe09a43758855104608543248ad305060a1c1cb893f06d20db4039829f05aa52f458d42d5807e2c5416a8ad2853f192436782690dd6215c4088ad3053e2c6c16ac3ad0c9629c497493a2853f24fc583852322ae1a62138c27f05a909a614f8d7083df00fc141827f04d201bc14f8adb028218cc782827105ae07ba138c03f053e21ac0a0806f15b618cc37386070722299a134c6cd007e0a0c13f825d0dd62154411826907160da41b2827303e63f049d1930d04e224b456482150c92193c56786330d2e1a6438c84ad158e148c8458ac50746069c58b804c84e300fc36686eb10aa208c7e093a3007e023a0f9c03f1c5901ce0f5848503f607cc0398de91c0235b2134c6cd0dd621343d5825d1e0a09a455a8acb1ed60ca4397426980ba4c3478286cd0dd621343d58f1304ba09a4319830f15922acc9e28f6b0c920ca4138862a861f017412e86cd0dd62154411884d1e264c3413486331e0a0854324862b0d7a09c62e28fdc84d302ec5648ab325622c2a12fc01d2b39090e3738141072d08b632b843a834b3b542ed418f8a5615e208ac11514dd055e0379356829b0ab43ed410b8c76028c0858535029a115c547845120d24c3405f84a900a60c3c34c822d0516481413e88ff2aae2bfc144800f06fe34c40c784250ada11b451f84af0b163afa0a6c157029a14ec08592ef0c7614d40d2423f866a019a0d2d38f2515055e31d8e5f0a6a16ec2f184111db5053631d81570bba05340abc63b0a6a1aec2db945304be0d9a0a6c63b0a6a3a0c02988fe828f055c6f081548217028c31d871923061a547fe84a924e23a0c2ee928500a6042c2a7854107ce169a085c56f04e208fc43340a3899a18ec2cf9069261a0f7425092850b2a134427b85b3028e09a479480a301f614ca051d069261a014c35b86c50b6e37846c684d10c76042c97880a32a1e432401f81a48217053408541a58dba1adc26881a52a3a151c0a6879320dd069626885b7113641a421381a502024bc43c9837b24ae37741c5824284d318ecb07859e848712ec1b7844b028209a20a3d069261a014c36283dd0b6e37846c684d1113618ec7c585b90d8228cc2758543043e088412192cf1bfa028c347814703ae47441b784fb1b36050422489bc8b67128431d859f20d24a141ee85b320d24c3402985b70b6916e64b388e08b6b34fc362823f146516ce268863b0b3e16dc834930d09424a142ca86b70b6608fc96e84a1250a3ca429981a502024bc428985370e2a1b922d9c27d043e44c4794923b1c161c0444990c88b531b047a781071e51167e9ad93dd263516562509069250a1504834930d00a60f7447f42e385c64ad22c8c3df1f0d0e2637f83888b031c1c9d0446993fe07d42348b908a5b357c6b2852d1a8515b67378d5d1d42369c2d48ea884b7088401f825a8ad3457c35e825287230c8433a83908ab708cc01f8aba8a9b14342878f4e8a63118c799872485d3213c42687f91e260ba2065c0cb1cc5109698690690c22172471f8e35093a38f42128d45050238841458e29218a594441a44258bce1094306867b0cf238a471b827d2c7638841e69648884b179c24e88250f6e1f1439e842500121784710828104fa35148938e288a37123422e885e89fb00c489a44d98ebe1f1424d93952599135601a806718d6033c71144bb9a6636ec25d906b02de34da25dcdbb1a5a34ba257c993128e0ef44a8434d869a35a224ccb9512f112262c48978890b37a41e781671ab512062b481291b0e473223bc4a50ce50b566c282d488db359471d8e7b1d923ac40679648885b1adc2164467804a006c12d44559ce6126c73d444f82823c62219c4a51f790d1e26185571fbe0d1c3cc84330b0511362aa85aa8897249c4b2812d127a027488c891a889324f40968dd482432c5ca4d411f823e0482222c6330f261a5208aca93022a26f221ec3db1aed10de22592f2886718dc05a844109764092216c6bb0d7e470a20fcb190c0a2c4a20cc337229d105e90d87a088174b5c9204139827200aa0a1c559028610f2201c63722ba111c10e4279829648dc4978279204d0ce619c8d2a88031b345bf43fd898e10aa1f8c69109090fb604a840b084104ae326812a87d746bc9d1419b807e101c3d883150842066c83243e781d241621f1d5771d4d0f2612d82212155087610e8628874b3fdc87e435f9ace48946d942b385662f820bbd3f30a2902ee01f80ba821b3b342f68e84817702ec950805d021a02ec3038e2c826f110431640bb817601740bb8137275e1b4437588550e564dec9da82ad07720d5c42d8683076e0c248a7900907490d5e9bd86490c9e23cc716423d87660eac4ed4177a6f60f241f1835707564dec1e483e3047a02ec1ab935f00ba1b1c2ac835f076e4ebc953855f02ed0d7e15683b926fe453c1d2868920110d5e55e86eb109a3c4c9d7805d06ae023c02e8ac506be2aba1abc05d011e2b1a11ec3e307924dec02e87a7169e1bac4278857102208f49d78b4f0dd6213478983ab00ba05dc1f2855f2b720d5c953423d8ff2) (q (ReplayFast.packedGroup 6 0xb940e281471b4201ec00480191cee02c42c6820302be05bc0b48dd31bde426c7398d8700b60f541a9420380f60dcc45f820910ed06860e281471b4201ec00480191cee031402a802f1cf216340b98ff50e661ce43e8877f05d641041cf8e0e828f006473b80db01be03746a98e6d1c420f3c0e28fc31cf104062478e7280130024070c49f1b41002673c80191cee051c7388009014f4b9c7394009828e39c407080b5020202cc0538e2111ee39b40048d53003239dc87092250e661cf415a82c505761eec3f28e5d1cd640b48a58e7f0c2218947af8e74828f038405a81010166029c71088f71cda00246a980191cee051c87092250e7a0ad416282bb0fca3974735902d229639fc31281a1036f123473a414781c202d408080b3014e388447b80091aa639e400c8e77016233340af841502e2374c41f80f90a1e14341ef8f8705cd038605a81010166029c71088f71cda00246a980191cee116c22f84631cea39c41ee865b2b260b5470780e1058e06dc42240e18012354c73c8ccd02be10540b88dd300a2038407c888481c302c402880f9028d029e0048d53005e39e408080191cee16347fa81730e6a1ce439e87410efe1f948208e0f01c239c4053845b08be08b2053c0191cee031405892c5011212cc6e9848d014d03860048d531cf200bc7fa873d0fca1cd43a080191cee163408080b108c642ec28d92c501c102b62368dd2801339cc06d8da100f6038c71080e51cda39e408080191cee031466684251ce2011c004845b08be39d41ee853d0cb6564c16a852b1c1e06bc0e080ad219e067c6e980f101ee22246f7850f02fa59ba056c48f00b616343bb87730eda1f940568779224a0c341014009803239dc24780e31c4239e40808afd0fc21f7c7ea87d30e82085c004841c842f036c6d080e31c424b146e980c50162022410b81af0a56112e0078e0e884b038c71080db1b42006473b846315fa0dde3f08fd52a950b9e7368e5d090a3fdc95b42c19c1e08b6aca8e74842f031405892c501123bcc0704101803239dc73d81010377161c73c41a1803239dc0628e7d21fa19fc8e741019cf639cc24f8da10376388407180cb01ce39d2065c0e31aa600bc0d080191cee12447e680e91cda038c6a9807b00b6006473b8491018a02d40588ccd08b6118c16092711ce239ac1ee928505c2114c30880cb0f363f6c3ce87370e9a49fc8708485039a37bc0af80531c1e04040a340cb85760b8402d82a1236e085c72e8f290896032c0e681d11c1e04046f741bb80f6016c00c8e77092203140e381bb07063f5c0f68d5301ca39b433f8e7c8377068400c8e77092206ec6a980e51cda0b941708e6f1cd608b43ef87d30e820b9c73a83db08be35e41ce8e0e85cf006473b80c50166189416092b71cba452c15a839d08920232160c45b08c622d41ee8e70845b00642348e768377068400c8e770922031401781ed0e861f84259845b08be118c73a8e7107ba22d473582c10376021a0f6c02f0e6e07b20d0c05b003239dc24880c51cfe0b9c73680e91c420ddc73a83db08be12cc0d087e10fbe10943e9822c86ef39fc1738e6d01ca03a4710805b003239dc1bb84eb10ba1f843ee84251002196411c44eb85ce39b40748e21038e006473b8491018a02d432886530a6239c421287e1100612cc2b3845b0a564a12212cfd5205d0dde6a9802f1c4201ec00c8e7700161ccc0f642e780f6016c00c8e770922031405a80b1199a0b9c33e883b07061f843ef87dd1c421cdc3a087d1002a40e4071848503a239bc7078d5301ce37bc01790e11cea0404212815f08b6118c0aa950d1ce20ddcae38f4f1e51127e06f80db053112166a996651cb911a63a88e7c88971cdc87e4449835e383a0f6cff51cf1039e6a9802f003239dc248955481c3374c053c46d1ce9006607080e71b42354c22490e10e6a1d0439987c50f2e039c6a980e11b4200bc0758e2101da39b40628ccd03da029c05481c7038a07040e18e7b1cde383c6f7839d28ee39ac2128e752382118472e8e71003239ca0f6c1ed1cfe039c0708da101d638840768e6d018a11a4225446d835e383c07d92da88d31cd43a087371aa6015421791b30afa18947358e631bd611540d785411c1d115e9958e0e889739d42788e728893039c6a980eb1c4208960b98e7883db39e40768e6d05ce039c6a9805501c23684017807b01d638840628ff50e6607b473d849f038e1f420f6c0ed01ce03846d080eb1c42354c0178ff50e6e015473681ed1c1e0704112874683db1cd43a0873303da39c40768e6d05ce039c6a9805501c23684017807b01d63884062822516be1f4473781c31bde109423094771ce9109604582bb073a39aa112c49d1ce507b60768e6d05ce039c6a9805501c23684017807b01d638840628ccd1ce6127473c8ff50e661cd439d87c516be1f443a087a51cde071c0e081c31cf6383c6f780191cba41cc16281ec8033040407380eb00320664887950d0dc60dc42a68f468033040400c850f0a1a10741ea8f868033040407380eb01624c046ab83771e8e0f7c1128f4f003214fc276441f9c42354c790816d2136374a208cca30e11100e20186b121210f9e58b92c6872311a489b4367a8320d9a1bfc33723910da615282d886cf00fc589436595ba02ec49e4329807e19b49bd430f80820b4c2cb42d58a82) (ReplayFast.packedGroup 6 0x18600c8e7708c601847384065803239dc0038e7b008e38842c58491018a00dc0dc80751ce20184a4b808880c3005400c8e77016a116c22f92851ce9011e0038e7b016a02c405988ed01d2368473680471ba601843b88065028e383c0e681b301ea0672032c0610e8602c405980b511da36840718d53005e005400c8e77018a443441b808b1ce239d422d928480c3011c6e980b1016602d44768da101c6354c39b90e102e239e2023c015000e39ec5178e0f039a002405880b3016a23b46d0807b01c6354c01780e91cda006473b80071cf6124420482e505c239bc1cc8e6a802b14ac00a80471c1e01846d081af036638846e980e301d20194027829080cb00242958015008e383c0308da10366374c07e80071ad6073a030c007001214ac0238d6b1c1e005406e8e21035a374c07e83312c31011e00c8e77000e39ec248800901620e6c737839f066e074c73580471b42036c06f80dd1aa639b4710911f0b160f3c3bf832d02be107a023c009073639bc1cf8e6b000e39ec0e980191cee124406280471cda03a40728e211aa601540f6963e808f002400a839f1cd601fc1cd8e6f05d6001c73d81d3003239dc06280471aa6038c710858b00c20f3c0dc82051ba6057c0218886808f006473b80071cf612440179682802b006473b80071cf606ec0238e2101c600546d080071cf6039c73980cb1ce9011e00c8e77000e39ec2488009018a02c42c581c700ca39bc0238def0aca20243c0820102d239e203ac463292e42ea032c0071cf6006473b80151b42018456b83cf1cda03946a994cb1cf101860038e7b038e006473b858b00f6124406287790f0220043f2856710ba12cc385867708be39fc8de8e750c4a0bac3e8802180b639ca00ac0191cee001c73d84910012031405880db01be03746a98e6d1c4201542c58021008e39bc1e782e515ae1de400a85a31185011e08181c706e205542b2815f10121e041004021803239dc0038e7b01ba38842c580db018a37bc790868d0efa1cdc03a40078012006473b80c5008e008471082e7000e39c40308d530406135401a87330e6a1ce43b687410efe068470780e1217601941008da10b0a037c1278e6d0a560f3c0cf8e6f01ee0b1a070c15d01c106860038e710032008403082031aa6135439987bb001239dc058810703564cac0d0415d800e39c400c802100c2080c6a984d50e661eec71080091cee02c40d780ad1c1e39d408381ab0a5610e2030c0070042388400480b101b6368403081af0372383c6e98107066206ac0219191026101860038e71003239dc06d8da10012011c0108e2105ce42ec39f876d02ba355c1cd94ab1bde0184707415d81ca39b402380211c4239bc1e789f2800f39e40ae8d5301b636840728e6d0012011c0108e2105ce006473b80c50162163411581af015a383c73a8147091a0d2c1cf8001000e485c735422b845605746a980db1b42002402380211c420b9c00c8e771da61e043f282bb045a0f747398e7508be2bf215dc0191cee08ac0108e210012011c1738ed30ef61d042c6815d1aa6036c6d080e51cda031486580890576117c1ee8e7485cf07140e18e6f058f355c6f7422d81b6368400486b90d7e333401c80371cba374c07e909284570084710804700121af435c80b1199a057c0b4880d1bdd05760108e21003239dc0ae8def1b2a39ca056c1b9015905760318021008e0024081966f0332002402380b10206057419780511b0e0ffcb0b42038042011c00486bd0d7202c4666815f101a3c82010c04700121af435c80b1199a038c6a9822d040639c405a80b311ee39b405888ed1b42038c6a980090d721afc00c8e77199a438439987970042116c22f8e7507ba0b54a298e0f0c220aec42281b31ba603f4028802b1f0e08ac72e91b71cd50aee00482c51cba014c69f4021a1c21cd43a0802f00121ae435f80c5199a489495b8089056a051c72e8e0f00a60e3c0d98d3f080a0cc40108dd2840702d405988f71cda02c44768da101c6354c00486b90d7e006473b80c5199a118c1018e0f057643b491281b3056a0b146e98e5d01fa013c7c3838f07aa172470142bb8162038c6a9804700121af435c8ccd045b057c4068414840702c405980b511da368400c8e7708c623dc73680e31aa600240a382032449068629581a08407080c20a414780121af435c86bf199a0aec0a34217945e14ac2a081a1887239d2023c1a1008e39ca104ce7902d237ba023c0471ce2036c6d0803b003239dc231954b0f8e1f4c3a082168343011c73880191cee354c3008e72808f006473b8101008d051e9058e6a80eb40346a940479cf2011c00480751aa6051c0b9841502e238841b88fb51ba501d600486b90d7e145c00486b90d7e0dc4081807521c9051e0238009003239dc6a981471c4216340d08def06e2040c8878e7300a24a6c3df852509de073e01f81308343051c71081a11eaa1ce480641a1834200220a3c009016a02c405988ed1b424384399875f028e37bc0d0d0370736383a0a3c00906e242ca023c0090d7a1ae435f80191cee02d40598ccd1cde051c6d080471c42038c47b8d531cda0b940d081cb039e383c6f78e730406438439987c500be55141ea8e7505aa16a422d82e68407057c19b93f28343354c017807b018a405a023ce6f0342354c0238e790342354c0728e6d079e))))) (q (q (q (ReplayFast.packedGroup 6 0x2209ac07906dd001e0318006820300fc8f840c581f200fcb0c4007800e10ba02bc45b08c244746d04007800e011c0058051084e354c73980c500ae39d405380a396fa368202bcd531ce639e40ac8e7d00024f741ee84a10836134c051901901ce076477b819706dd001e73c8e77000e163471081351cf6076c00081a10861001e09a8e7b00ae39c473b8047199a001c0cd8def020204fa0cdc05101f205ec7da9123025e1b8c19790f50a1a164209fc007000239cc09f81c9028f3774707413f9cee002c7ac813d0e6604fc8e58d52827f04d473d800703b600040d040078336001a09ec7c50ebe1074009813c800f39dc71080d7026a39ec02b8e7100a2002c6a981a51b4204fc8708147032e1cf40f287e508da39d42468006834b035c005800112d2116c2398e75091a42fa0a3c0d7001600bc87087350e721d043bf808923ae410422d82c0826b39dc2488e790b0e157402b8e7100a2011c00581351c423cf46f781a5028e354c0c3851312f1051e0058146834b0744005875f100240dc2b28e0f0a5628ba0a3c0d3207d04d60238135001207ac921413f808e002c8bd8449122104d602b8e71018b011c07c814680af39e473b80470016031473d8587092204d471080571bde4bd46a98c6b0e7a1f940ae885e80af071c06b84910b0e002c0d782390aca14ac02b8e0f206e1da43f281a480af002c07d815d035612cc0ef87e100ae39bc3b183bf027d06be06b87f30fc606960ae84b2826b39dc0628e7b092239e42c3800b000204d46f781a503a2383c51781d50a5608342b281871006354c39b8c6a834b39dc09a8def001605947394135800205ec88540c5800204d471081db018a06860c38212818b011c1f481351c4206846f78e770016354c63587330ebe1eec10b80c4826b0fa402381351bde068697a842a826b04d46a9819b80f2011c0044135826a07ac0238063032e00220b8c8eb1cfd05b66a9800b07c105967e8954a82bb000422d846302650566005847908d636840538e74828f00fcb0b413392d23682081c00b21c21ce43df87330ebe029c2928e750b1a161c7108e7b22460b5407bc0c51bdd011e07b80471f0103de02380f7085210340818e7d008e39dc005895f12f212c44c09019130601fc96e806e8207011c07b842907fe103428084ff00a239f473c8e7709de002c00095691ce610c4247803f02523d8407880fb1bde144c91b8e0f020607240a38e151cea0fcc0708a8f0cb604cc3c941478016551422f87cb1b421efc4ea85250b1a3882081c96112ca181c4b140f7a1aa465408140e181c257f44cc40e18c0e1322023c0e11ce203dc73a83d9008e13bc00089691b4200ec23083f70f7a1f14aa28e7281ef03dc73c4103801615e44bb8e7a81ef011c00084a109a60384277919108a25414a32802707aa140c23d8da11ce612840058e7d085e039c07b8e211af639ec99581e51c1e37bc0d791c481ef061c10740e1808e000421383ff1cfa03842be93dd0942134c07380f7034e35aa07bc1bf1aa639e416a8e0f03b607947108def019e1422073c6770c2239cc00080c30f260b7c73f83f3093a1742070c4271aa6011c0008e731cf214042778e7501c239ec25184d300163334aa287cf0e7a01b43488e6c81c30f6c0058d7b014e38844ea8da0819722cc29340c5a06e383a053c4f121c1022ea998dee808f39e42038e71008e09648c884b91f4e116c277800b1ce60f5c0458def204e029c73d84d90f7a1fbc1fa80bb0a4d029e7a192428117002c0bd8e211af615ec73d4047841e3884203800b199a39c47d386b70d76136c07f842d02b237bc0238d530086069473e86f90bfe01fe4be8c071305011e73c845b09de00d47fa87330e6a1d7c3c283f70026210a005c00b1c42022c6a984151cf205c46e98fb5008e39dc000807f097e4b5c0238e770016388403f859b0116354c20a8e7902e2374c89194db1f69022e0238e7702be109c0058e2100fe1674045850b008600fc032408b808e39dc0058e2100fe166c73d8e79084e39c426686fb1cfa39cc1eb954d0f8e1e1401f815f025a374c29c83fb0c1624f2032c12d025203fc2814047801638840af800100fe082c023800b1c42057c0ec81d706f6019488e878b0df6066c88b803f06ca04b46e94065801638840eb806480ff002c80e8e2080cb10546a940478016388403f81db1cf6075470780bf00ca37bc0238e711b42057c73c803f02ca39cc6e9812d080e35ac9428e7508be36aa03fc15f0002002c1058e2080eb2f742f94065801638840eb80011f9d018606696150111011e6d080a71cf100661eb8e728017002c104401588c6391a005c00b1ba605bc73c400b844a354c0af804301f200fc0944009807e04b2003c45f0965000605880090d72011c71080011b42036c6a9800702be05b420f8dd3065e012424040078002368406d8d5301be39b40038e7b008e388400c8e77018a00540058e6a802b01540e384911cc61cdc806400b8002368406d8d5300aa037c73680071cf6011c71081c7003239dc2c5849100121af435c86bf018a333490583991c1e39bc03e83cf2b1d00060038e7b008e388400c8e770b161244062807b00c212cc3ef87dd0fc61d043bf801515ae02240008039005e002c72e8d53051639b4185808c802b01946e980471c42005405881af0895) (ReplayFast.packedGroup 6 0x3240e381b90b12005410084270efa39c4030cfd500c1011e6a980c7002739d4218855d1cf2001c6e98d530062002c00084a10026011c26980670e661f143af90db1bde018c9ee8e7308aa39f40738423037e078c1f9874b1cde18941754047800e374c018800b0002116c2378da1008e06e40d981471c41004e73c80071ba6354c018800b00ce1ccc3e2875f1002436c6f7801300c739c4030d54d1ce5004e2c28d530afa14ac2ae80071ba600c400580011cfa39cc22a8bdb0aca39fc0e990891cdd00360068d53084e0052006c015000e374c01b800b0002018c02390e1108a116c3998735056a1f143b68fa92aba39b40098e0f01ea4b0408b84ef0682440cab8800d0bb2001c6e980f5000202241a282f50c523f140df819c802739b415a80071ba6002c03080831cfe022473991b507aa004c964961a811339fc6fe93dd1cea39cc1ed91b48107000400640619cda0ad402980071ba6002c12d8345044217642eb80ff000e374c07880f31b7e37bc31481dd021100560448061000e374c00a80f31bde03d470780f1021639dc73e800b051639b433f81dd00f254340aa956902822682030c10b0106000472e8061056a0afc1628e6d05ea0c9a030c0071ba600540098e77019a00dc04387431faa0182044cd53000e374c00a80131cee033401b800b00ce1ccc3e2806180be39ca00ac0071ba600dc00580151aa6040487040159cee005473c8133000e374c01b800b00c2116c04481190eae1d743b687f5011639ec2c3852481170f740038dd305aa564c707852b219e1dd471081cb167a39ba044ce77019a04cc00a83dd1ce6123c030845b09de022473e8eb3011619e433f8e7f1cda12a4229828b2619022e73b8e73091e03340038dd3006e002c25b87e10fbe1d6c3a090b68113116c73c800b000216142c685871c4239ec24181db05aa0b7c1098e0f0302022a030ce771ce6123c73c8133019a001c6e980370002022403087430e923f543f284b315fa161c7108e7b0846120c73e867f07e60bec7364133800e374c01b8e771cea343c73941018202211200ace771ce2002c0038dd31cf242ec3a1875b019a13d485780130029042e73b80cd000e374c01b800b1cf2042c73884f5217600543a1801304d5042e73c86771cee03340038dd3006e020c0058e73091e018422d845f1cea0f740998e21027e11c416a853d2b26383c282852b0216354c081823e82170f7459e810b1d6504fe73b8e73091e39e433b800b1cf6161c87384b71aa61f7426c8def06523cfa099c48f000e374c01b806108be39d422d80cd0016163489287e30efe080482081c71c1e0b5473d413180021f22081c0071ba606cc07a87330e6a1db43a0819f000e374c0d98001039a072c73d8e6f094e23ec47881a482031cd47d480ff8762045a062c0071ba606b407a800b1cf2031485781a11aa503de0038dd30ee24212062c0071ba607046c98e77019e1d64738857d0a56363a056c52b0af901fe06a81fe8077001c6e9800b03ca076c0f08def1c42383c0d6868c806b13dc026400f98d6406c28d4007800e39ca004c0351fe9001e03f8e79000e1614005800909de155428180ff001e37bc29287ef0f8a1d7c26c9545206e39ec22b8e74801f001c004855500fe140c07f919115ca13bc73883d71cf21614005800122464ec47108e0f1af639ecb37817d1aa600d406780670e6a1ce43c2877f0ac2410422d8132801300ec6d08009018a37ba004c00f000200ec6d088410c8a001c2ab807f1ce2002c2618e7708fe10ac0b280091c1e061c07d932b0b4500ee007800701ee130c73b400f801600044b48da1015a39d40078def25ea04c2007c0ad1cea125400089691b4201fc738846100760f5c73c80070b0a002c86890450f8e1f2c29587851eaa1efc00483f9206e14a470780bb1b3e003a056c00112d2368407b8e77000e161400580ad1bde040422a859b1c42040caeb8e0e82073eec82040ad81ee39dc03f8e71000e002c97a8d5321c21ccc3e2954d1cf6166c0f294771c4202b40ac41019cf201fc73880070b0a002c86887cb1eaa1efc81b85291c1e013407d810081ef01fc73880070b0a123c0ae80cd06ee12ca03fc00b1ce601fc73b8b7d1b4203dc73a81030263029c6a9410380fe066a07bc07f1cee109c6a983dd08d64f745be8da100a2002c87087330e721d7c3df810309de106c986813101f203ec07b413191ca04c2081ce79000e1614005852480ff12b4218813f1ce6123c0038585000201fc1ee83b51cea1f246d080cd08be12cc3f08fd52a8901fe2778e73037601fc6a980d302da034c73c848f000e16140db84b31b42116c081407f89de39cc73c848f095a001c2c2800b0a4a1bec203840d0fde1fc473e87c50fc21d44aa284231cda39d42f283f300fe1d948e98187299d06ee27f84ef1ce639e424784ad000e161400585250fde1fc43e287e12a8a39d40e1856b0375070e98a85a28377129c547928708b6368406684b2836f2df473b800112d2001c2c280d3035505b60b687e0835f109c6a941ab88b611cc0db84b2834b39ac6f58e6c827b070c346813d0ef106862138e708337109c73b41599c1e00ec00385850016011c8768b7921c2116c73b8e750e7212843bf90411c42166c7da91230dc6571c2884047a1c2031c8744007808e001c6a9813f80f2)) (q (ReplayFast.packedGroup 6 0x24710800d03ae00042c28f4b002a39dc0098e751ce612540078d52802b00247108001001a075c10580091c4200542cd8e7b1cf2003473980131cea002c00081811aa6029c6d084c309ee008a00ac0091c4200340098e751ce60f6c0038dd30016000479f8d53006239e40538da12a8a02945be87cb0f0a39c43df929f09ea116c01a8526801f002471080131cea001c6e9800b0062034c00780671ce21cf43f284b308b6117c8268da0801b00346f780131cea39cc00a9544803312aca7e4015800e374c07980131cea0f6c24a800b00021f1c3e587d31eaa10ec96690371a1a39ec7078e6f11d60e74923400d800e374c6f780131cea39cc24a800b08b6003473884611b4244746a9803d21a21f2c3e78f550e7a02846f2400d801a39dc73980151b4206bc0098e750016029a00ac00d16fa39da006c45b002639d40048e2108be11746d0904d1ce10026739800d002a36840048e770b16035c0098e7500020f6c00c8e7100be3f543f0801e8033004c73a83db0012003473b858b01ae125c22e84b30fc23f5402f400d802639d40068e7107b200240038dd3001639cc7788e78801b39e40068009038e001c6e98589035e00c47fa8fe1210d00360038dd30372028a004c0131cea002424a8e728013002473f800d1cde071473c8e7b002639d404080071ba6000400c8d530062033c7fa80470e6a1ce417282eb0e821dfc73687d9004e00ec0f08da10b1a383c1668e77035a1d647f58e708033002473f800d1cde39e473d80131cea001c6e98001006e008400c82e505d639b43ec828b03c2397470780f5035a012c2138e7d1ce2172c1ec8d9107f61f0c3ae404b800e374c73d80091cfe00040068e6f006e008400c82eb0fb2078470781ad03ca37bc73c800b1cee163409e8e72806f39ec2558e7903d6001c6e9800b199a035c06480d51cee3684736804102121a3c16981e51cfa0a2c0c98427061e39742f18e712422172c18a84f512d5006673d80091cfe12ac0068e6f038a39e40098e750102001c6e980010e9a1d4c3e887410f4a1de40138da1008200640d680971c1e0ad40f080c305f63f247364019838a004c73a80810e9a1d043e88779004e36847eb87c1001601fc7698e6d1cee109c73e80191ce1009e0e280071ba6002c0dc8015225601fc15a91131cd900260068e6f038a39e40098e750102001c6e982f3001239c40138da1006e032400a81af008f01540234027801a39bc17981c51cf2004c73a8081000e374c0138d5300aa00c406780479f3a3fd2013c0091ce2003473782f31cf239cc02d819b002639d4040800101ae163465787e5003f06ac3e44009804239e40068e6f0012032406a8da11cda39f400c87bd0f8a588c7394019802639d41ec80071ba613d401e83fb07ee172c22d81831cb900260098e750102071417980091aa60f640038dd309ea00f47eb87c100ae0fda004c055019e3e74004400d9cf600040b8800d1cf6079c0008019094623d44738e6d1cd60bb40098e750c2639c473e867b1ce6588c2f38256801b00640d780cf000e374c0188e7b03ce000400c84a311ea39e47fa87350e822df46d081b9010e0afc0068e7c803339e473b80011cf623ac73f8e73002639d41ed8e7d0cf246d47ea87e1224900560038dd30372005200bd2bf0af1004e00b8da10026010473c80071ba60004739809908b611bc2398e77003e39c2009c0191cf6005c6d08e79086a354c009804701a239dc736846f030639cc011c0071ba6002c5be804d1ce213d4065954c8033006400b8da108e639c42378e7708b639e40038dd31ce6007e94f87bd0f8a552a00cc0171b42000404e80071ba6009c738803d094e008c70780f500fa005c6d08001056a018400f804100961144a298d531cba14ac30880551b1e388424182df054e39ac10d82a10f3600643904061802e36840008098804f005c0988da08047005c6d08001004639dc0308e7b094e078406182df2656006c01381070132025c7a6914f08b60ad447582f91cfe39b424983c480c3005c6d08435004639dc0238e790b0e124488e845b08e639c403184b300c21f82031c0231cee39e400b8da1086a011c88e84731ce2001c6e984f518fa0364736896f06b24d22023cd5301a6004a011c0171b4210d40008ccd094211bc0118e7b223a02648248d530026007c06784531c4218e42cc8ddc804711bc2a081e105aa12d400f85c3013618e446485971fcd005e73c80071ba600dc00b8e21019206e403180151cf6008c70785410afa39c427a94771bde05842c292ee8047005c71080071ba606e400a8e7901ea070407b875b1b220314738877b0afa1dbc01140179cf2001c6e9800b002e354c06390e1008e383c0d98759020600540568e70808f005c6a9800b1cf239cc87087390f7e1cd43c287330f8a10d40238e7b000e374c2a080830afa39c427a83d721a24c0c29383fb093a181c12e40179ce639e40038dd30016020c2138e711cfa13d400b8def030201ec73d954d0f8e1f2c7d487bf2582149c707814127e501ee0c08d82802f39cc1eb80071ba613d402d803700f6002c00080f3011239ec0ed808b21a24c0c05483f31bca005c3ec87610ed239ac3c287f504360fec7f7852681171f1c7d481bd215d022686d8f572a99020e0038dd3037a0052031c435008e001c6e98e790016) (q (ReplayFast.packedGroup 6 0x208c395878f25664f0424780d90245029e01f81f11581003601f800d02823fc40538af507561002006c00d02823fc401f80272835003605386cf02823fc40068ba7075604fa006d4a1028a050c0068147014e1b2c3c68ff32855051e1f6804c801b050c8b5800d208505160a086ef1fe22284159414382823fc4545413f828200fca0b413d9e3e48da07fc0ff182d04e607f9682826703fc1c1413181fe5a32091c0ff2411046608c8cf8824318c4132411f8756095208dd3ef08a504661958c96822f03a447c40c58cee179432e806f0c1d01d60628075237602643028366822324f40a08364821f0bfc47d92ae82170bdc7828a62820f128c168410395023042042cad913ae02145374101825a1b1cacb40ff81fe00fc44740ff8766225207ec1130c2903be237918081b7044401140a1855a18e4455856911d218b2030c03f056a4dea027c02700c2013c206803f014240cc38086f301b50286050803f009e103401380dba77602ec58840a1807e0184379870122ca097c02783ff081e1bcc38091650db6136c37f840d21aa1b1c015816301fa03eca6a920f0215013e01f916d00c20284027812901f2009c23e8f6304ea144a050c47d0e021bcc86a810280c30284077847d0e02136cab2802724460182050c0a1064203bc8b690d5232203fc82a831328da11f438381010c4a41dc5c1847b01b5040607780a120de11f207fc02901fd0286077919121aa136c05080ff14c9028603c80ef15ca43548b69055014211f4215847b2422479a077c4db200643541ff80ef020215542a8850101fe041c289933f209a2bfc75b88f723cd041e0a2802a81ff18e42e280fe820303bc31c83ff09b6400c86a8b03055608ec3d040ff8556041a077c0ff07fe136c80184f907fe136c8ec83ff160603bc1ff87070a0204040a2810f15fe4cfa087c14509b6400c86a84e7048e402c16e40ef81fe0ffc20684db2006009c36388ff1e0e4ec407a923701de1b6c02e82708207013413840ff87fe03fc0818ef707fe43540138123055242cca5d90108207136c80190d522ca1c1c3d0839d07320aa4a89802a81ff3bdc013810f01fe48d48be8102821f0ffc2898145208503d607a802a81ff0ffc07f41038c6215fa07fc11d2085009eade80ff09b6009c95c810e804f03fc7268337004e15542a8850124d2040c01f8d888207136c91b8ffb023e3cbc7b0842a81ff43547268337004e1b8c26d86c722ca040c8b692690e0e103c07f8b4302150406080916c821f00fc07f81288217171c0d1801d082d041e31591a50c5d009e19b802682070ffc8b64101881e00aa013c02709b645b437186c701fe103c44440278dc600fc93485c50b8618e426d86c722be0ab409180fb004e3e1c16d407180e2141a07fc1510dc620a206dc0db085503de64b870881eb088c11093f91ed1010e285804300c903ce88d92b927aa141201bc92b006e277408989c081e3003c7d940ef804a006c7bd8ece814742c405140e7a74616c40ab93ae81c300fc0da40d7807e4dd206ac02501fa0a7200fc0d5007e007c9e883670c0a1faa06ac0c5007e007c0878e648197032c3058af2819730343048af281930f4c5f18f84818b03844ce89950c160d9a05bc4db1f4102ce0598901123e07e449240b3816e13cc4d440a9807e0e5a053c1410dd502961d5890680cb019428540a3869e40c2006c01b0019028626f8436813b182c340409b87160ce204cd63503d1025e8b287010de5025612591170235022e96b84188077101c86a84c3233600ec1c484dd10823fb40fe40898c9e18249ec4087a8fe1a0a041c1791385015602a8a74810316dc44d407f807e0ecc011407d8756255203dced11ada36d40538ecc80cf0cdc157406391de40f434d404b807e012c9bd405f804a44ca02dc3f31bad015e38486b3074101562ad8b4a809718f42a9804b00aa152402b832100b60b7416b8093054a1f6458b869a80b7015431e855300ae1c246f880910a92012c86f805b054a0b3c1f3405b86421acc31e82d90742024c475869b097a4b5c0304057807e016c37e80550aa6015c2a4805f0122437c04980c3115e018602e93ba80bf0c8402584bd09561a6202dc0550aa61bf402b809500b606a42a4863d05520a940158b1720b9016e89d86bf2b9e219a02ac04b0c7a154c2a0843f00b6015402f870880ab1acc1908e9d07460e9c47a80930996015202fc32100b6110c31e904305ba55f404a82a90055016e223804b2ba6110c21f85410aa618f4012801b067e3b6c74e83a711ea0c8c152809309960b7409090950dfa1c64554805b04ca3784371815101de175c0d1828d050250ca02dc33f1d3a006c5548719041e0cec19f8e9d00361bf4554820f29a6378437181890bae09e40d1404b8096154c9c785450d6213a402b80950271015e2a985490c7a4b1c1f88369162d015631e82d905ba526c1548f288097024401f81b0808f109c829403d927a2bc201dd195068d00de088810f156100d626b82e880634f9404b93eb0285009e02493d480471c7449640218d9e08dc2f8401f95b609a200acbcb12f6147c602401386fa396c77c400f894a10a2006c0252521002e7468efd0bda3baa004ce8f0bd63bb2003c0b305f624c2000c00d1ce6002471080131cea001c6e9800b002a39dc0008f3f1aa600c406991e48003) (ReplayFast.packedGroup 6 0x18bc1678c85005f00bc6aa405999e233cc0028ce101a21c1436286fd0d8e1c0c36480592c360f7467a84fd2b1603dc3e793d30e7a057c0364059800a33840688cf108d601649158cf4810f001414c406b8d5e1b0c3818f050c563f2a02cccf108f23212020c04101dd0156a088c10807305048514005800a0382003c233148d00160028055000e00e4057805c80730554003c0590ece00142f286af00d6001c19380e501be4aec141827d19ee31a46428cc119e600e48ed40078d5e1ab4060800680d71d9c35786ad01da0424a78832680b3001402a83190d5e1acc092805921b2053c21840598d5e1ab414285fe80ab45ac00240358e0a1bf4af292e4800b00d402a86af0e06021c67e8159051e31d4019809f2a1e001428c84770952347c68b843d1a39001635780550e0600d4043809f2a1e00140ac8cfd051e31d4019828319b2016436183671a5218a4178812f00d6050c1ad8147027243cc0638c8a813f1b0c3358fcb1a5101ae0af8cfd0d8600d402a87050d5e1ab437e87030d6214646948fcb1f7a01ac691873306561d7c208817f195a145481b92ef1965021e01a86ad0d661ac4043809f051e428cafb81510292402a04fc6c306ce1acc08580010bd633ca043c08706320c7c02c86ad0d661ac404f80c302a60d8ca6b922120a20e1204fc6c50d86015402c86ad0d8e1ac4afb85112b760a2c142828f235601d43ca40878d8600d436489a480b301543588059010e462c04f831f06323c2204fc09f05ea22ba04fc7050dfa3cd405540878d861b1c36480a9025a046202cc6c3006a1b2403c93cf2bee402c4d2403580aa032436492a300aa016406480cf02462154395884f0d5e1c0ca87800501a6021c64580350b0a0c2436493ad0d0e04c404f80cd14d20b240ac40cd80aa016435787032a1e0ab4002409f819a124c1d883b3013e525c04641318d8e1b2456f83b1026100d635786c70e06543c0028061006a04c61568a90806b02ec006884f0e0a1abc37e87030d9204c49ba8c53186a027c01a8bc5080630a2098c0bb001a2154395813119b20c249d6868705e204cc05d40d381921b143648728819f1b1402a814101761b241dd40c98d5e015402c87032a1e001406780d30c1205047828cdb0d8a015436386c30ae60504afd86af0e06543c38286fd0ce646ac25480bf0aea49cc6128c2f006a0322069c6af00aa0164381950f000a034c7258d29026258720a3cd1f02670d6c0994139843243dc853413399fa056414792b518ea3ee401987332cb904c61418cfc825f129c9718d170bda3364782836d19f9034e02a86af0e06016435686b1043a1442067c6af00aa0164381950f000a184430380cf1a5211dc33984a91a3e122c68b8d1d07b62c143e387d30876117c6458087859a021a067c05500b2181c067884f0245033e3038cfd0e061abca87800501a60b341658c8b019e3322069c8170c0e33f4364808719162a1c99480cf8072181c147828318ea336406382f1043201a43998fb904c60d6c05d40878d5e1c0c453405980aa1b1c037866b1a520d0c18486c900b24e8c03786c900ba003442a872b019e021c9ba40cfa52a0ecc151405980de1b1c38286b30dfa1c0c36480590caa017467e828328963e944ec841080b31b249d1405580aa033c072812f0d5e1bf43618703063a0a3c67e8cf3000217ac1b3806f0f2611147e2862880ab033c09783210d8a1b2414780d300aa02eca104055825e033c14780d3051602fc3618367064219dc36286c31982000467e80590bd233fc8898cf700aa09840988ca706ba33bc85688f119f604cc65a41318d8e4bd408c40d38d5a1acca7f40cf825e1ab435986c3028e033c1b3879102ba08c414b90a301a6336463a8033026202fc0a98cad070a059c4788cba826331d419086b11ffe122c1b08d271a2e45cc2f6836b1a52341c88982ef03a604e468f40d3828e04bc36180cf06ce05741188297214604c4632803306421acc3588ccf19b6444c66980d31aaa334425481571ffd04c60a3812f0d86033c1b3815d04620a5c85183210bd617a40b0815306d63ffc1b08c6d006634646808d1522260bbc0e981311a21058636180cf06ce17a42f5812f028e0c940ae8231052e428c35686b3070a346447592e282bb0c840ac815d051232f42f58cc282bb1b1436386c9052e119c8e88118819f04bc0a380cf0d8e1b0c19087050d8a1bf438186c902b20504054829708ce47441b280f682b333241448cfc819f04bc0a38325063a1acc3588231052e428c1ad814119b231d40678aed15d6055e2bb94d6819f348c3478b351a5232ec17880cf02e643e20a3c147063a1ab435986b125e205260a48156828f051c19086c30d920c944d28aeb00ba1e4c0a486ad0d661ac40abce9d0a29055619081518d921b0c4d24147825e1acca25412f850a0bdc1418325025e054413d412f825e051cafb8ffe825f009400e86c70d9204bc08c41518d661ac4afb80c329ae054c0f39170828f5794a8a4145867a484a064c0bb0faa1bb43738c2d0192182428e8c2e828702a467e400b807e2c42004c009001504fe2c98710811302244384009801217a42f38e88824700342b1410d909a3c4c427882d1c5a0fac9d740d99d6e2bfc82c93c3042102262fb810c8043193c30285af06b60034010937101123fbc227885505c6)))) (q (q (ReplayFast.packedGroup 6 0x5a46564033800e004438286ad0dfa1b0c36387030d92109c019841101be560497a8829110100d600380110d8e1b2464c80df25ea32dc0b48ca88067001c00882870032001438286c50d5e1ab437e86c30d8e1c0c36484270d3e17fc03a83670b56037c0554003800a323c64a82c5000500660088007006a063401c8007002200d40c6803300321b1c35686b11a4614445ea4033802200f400c8011000e00d40c6864900723fc442a872b006600640088007006a063402840338d8a1ab436186c70d623bec25684cd0a22242c04e8a80803300440038035031a038c324855d03b600cc3989367003201ba019c0050e0600440038035051a038c0ed87d905ae063436386c900a6090c01989290a422a52029c011007b001c01a818d0d92090c69140358d8e192436480350aba00f40299367005e25d2029c011000e050403c90a2807b00f400886c90486014a01ec011007a01540034053802200f438286fd0e06104201ac03500221ab4358803d0a22014c02b832b1a45015e008803d0d8e001c36286c30d92044402ac185267d014e00386c30d8e04d465040518d5a1b0c36386b10a220dba01ec0070d8e1b240c5812c806b1c1437e85a48023004400386ad0d861b1c36486b119f200bc1b78517023203e4ac0402f80f2001a008c011000e1c1437e87030b561e642d080e30fb223ac02b40198cce1eb2008c0070d5e1ab43618cfd19f233cc00880010bfe17ac1b380790f5900460038cfd084e33c467c86c50d861b1c3648281060a330447185cb006a01e4540942529c1001e00c8011000e001437e8703209e50dc251802f0d2d006635983a3007a004400c854103c2001c00286fd0e06018a01ec01100321ab435894770a2d006600c8011000e001437e87030d3e1a5c2688301020d006635986af0d5a00f42ff80110e0618bc0368019074100f6003803d09a2004425180050d5a1bf438186b100a2145c0f280c3060a1a5a028c007099a004425186b306e900be1838aa28023001c00286fd0e061a5c003803d0d621ab4288808500b2133436386c30d8a015437e8011098a01ac02980050e0a1c0c217838b0176014469e857119d234546938d051a36034417284952b1a00bc02b8cd7018a3c12028c06b000e00f435886ad0a22021402c842f0716131483386c50d8e41c426087050d5e1acc37e854725d60d448d980510a6e0322042c01100a600146908ce71a06344c06882e503a6126c07f406d800a001c37e87030d2d004601e80070982134402980050dfa1c0c34b9089002202146558d211972344c0b3806d201d02162178007007a131435886c50d8e41c435685110d920164b0b819080db1364399406b807a001c67d806b196a133467c85890d921ab435885111a1101ae003803d00d6075c07584cd042605ec08c406b8d5a1ac428a8cfb194e014c01e800719f205ac02c8197032a13144ea8c8521c21ccc26c8cf280a700f435686b118e6014c63885150656317c00380590d8a1b0c36384cd00aa31a40c48c610b1208546054053807a014c638800518ce001c36186c70e061b241958c5f01f251e48e88c5d05ba318c16284cd1539016636186c7099a0dba029cc6902fe31c41958c5e807b001c002904e806700146758cc9056e3372017c7b70e7a01b40af80a8800f10c42178c7b007a001c0728053018e016401780c70e06001416e86c50d8e41c436186c90066355464382c52c2e013408a8c9a80b3014c0028084807b001c0728053010e0164035800508b612e423c80c7007a02166718cbf0066355201ec0c7007a00be661802f18fd00f601991270e661cd43dd8741256e321c83f849507b617942f3843b11523232003c0e500a60014003845b08d611e46628ce501a63222003cc7b0d8a1b1c83880e500a6001436187030d920b74b0b804d01da4f7401e8cbf190632541228085000e045201ec61100a60134381800505ba016435686c30d8e1b240778c7f007a033414d92991e0903be0438053009a331c30886c50d5a1b0c36386c920420b1408a8aa12532324a076c703000a0b7436186c70d9233146728c89193a0b1408a40e580a603946378d0b08d603b2035c6af0d5a0c142fc806a81cb31ec072805301db318c0028c6718ba0b1438182dd0d8a1b1c83886c30d92585c026811518bd039663683db092a03940298c63000a319c02c808708b611e462e92b70e861cfc7ea87bb236a562c21d8c770bca1844182866e80d71b0c36280050d5e1c0c17e827305ae18ac0378aa100d633b466582b719bd01660298058810f348c63a8053000a1c1437e870319d633242178d1701a200cc1958d5508223474028808681cb1ab435884a30a22038206fc1890701034e1d292b6819b31748108c80818f001406880c719050166002829480a710bc35780530d921b1402c80870e0607dc1e4405980b209fc36186ad0d5e17fc06683670cd6033e66d961e819b0164217827f0d5a1abc02985ff010e0014066806f0cd6345c68e8c7519d633646948cb1092a034499040cd8d5e1c0c2198628819346c456a8190815f17ac1b340ab993617ac648409f8d8e1b2409640878d8a1b1c1ee846b083501660f780050d8a1c0c3648c6919e2021c10f8cfd2ad633cc02c85e50bce33fc25283050cde027c68592fd05b1027e634800519c20344357870319ea) (ReplayFast.packedGroup 6 0xe48038039001642343808505081e1b647c5800707fe006c03285bd00950196470810080971b64a568267293a47fc0a793a51fe603ec47f401ba8ba00e2008c0570079002e01f801b0016103c260871526221bcc008806500a2383402583ad153223541908b7d245a479c831404b8e2a1bcc02884590e2a1bcc02883bd098a12b401f8853172a04fc02b8505025203ec030803500960e4a005c0650022002c213800706b6099c8ff83cb007e019c035815b28e601b402883bd297101b61a6898080d7019c1ca9381265e414a008c00b28ba49d4a0f803f0e2a1bcc80080508017002c008860528ba2792033cf9f012e00ce36d80b68023002c33b840d00225174593803f075609b2008d45d168d002e0328427081a002c30281f2801719dc1ad800704ce47fc1e580670cee11dc1ad84ad002200fc0058b09077a01ac0198073061258c2035c089077a002a032c40d00ca01ac0368011007e4d32036c60500da00fc1d789d080db00fc565406b899a00fc9da4065899a0194033c341162101969cf86051c21018e2958582803f151c00f40618a96007a02fc447003d01760d3801e80b306a400f40578aa2007a02ac4e3003d00ce369803280a70d3c051404d80be0352021c2270085012e1d5808e8093128408d404384de08a201cc03f003500be03c957e8007000c4d2401ba776000e01f8003162202549bd400d89ba007a002ce95003d000e15c80050036000c35d84df09ba0de405d8141001a213c40b8005009a08c491993a3000a013400d800309ba138426f86bf0572041407a4003800a0134118802f0572092401f80bb028200344278817235238b401c8002805f00fc073401b817600fc0a0800d109e205c00d8231000a4d241aa913e80370134002c0bb0036172400280e08043044c9a3401b803602ec0038043005e0eac1d98341276a4e6c053890700421b349e48e2d00a23aec00f402f8036014c00d935f00360d049a480bb001a213c37387e9057219148e3801f0aa61c6c0174043800e0124194801b068202ec15c804b12ea015402183b70831015699c86148097006c05d800d109e050415c883904621fea024c2b90cda1314003801b068204b405d800d10aa050415c8645041e0c8434c8649103624e44c68dd0803702ec006803f00364e8c15c81410c8a012400f8337275e04344b686e104ee035c0338fb1076e1ff49ae40498aa602ec006884f007e006c9d182b902822154395864500964dd4095936880370ae404880bb00360ae41908645055a22bc55b91e70fb6024c2058793026d006e01f80bb26ea003442a872b109e205c0a082b9055a0cdc4578ab7074e02441dc814d1e22006c001852f0b5a173c118907d06124eb41ab93ae808700344268f130282113c7c887fd0c92015201ec545003d00d66b5801e800b2f3c01a80050482081c006884d1e261b8c01f838b11420cdc8b183b706223e442ae824d26f6457c0864035800a052c09e800500ae2bfc02c8337006a037407480e301d6479c02182b50dc605040af838b00ba410c01e80491b520d7a02ecc0f0099016604d800480af00fc02b845b000a057c1c58b4900f23fb40a0806106bd015e02b8005009a119c8f88b4880af56f400240558692007a029c3ab02f101464f9803f07662b0a001c00307a10126001927c8087000c4c340418006463a01ec0031e8d00ee00184128073000c6e7403180061a42017c0030e11001e01f80070f621adc37c8007072a15642038019808610ba003d195080e001c18a802f23360ed4322842102ea138400c8386800f00e4003863700ba001c3228234800f465486a85790072001c2b8803b015201c41078e3a8033049c2ac9267003205d401840078006156438480390176435438d805d0102001c59c403b807e0ed418a8251134900e62038559007600f402080790716464418a811d0a060ed401c92cb27ca1adc35d86bf04de2104215904b208612e4087822e808300fc20385590082006c0324041807e0c542ac8407007600f4094804905864fbc243403d807a131c25c808b057100f6203855900760b0c23f84410572024c045403b807e19149bd4039880e01dc1fe4035a5ae0dfa019c64f0d0900be01d8314803f00fc00f83b32755007e08f89ca8033171401282b1067a051409d93f8802300fc564400b807e2c3a003c35b000b02ec00540038d621c0c36386c30dfa1ab438280070006006403c8a5f0022001c0018a5f000a1c0c37e869700f2006436186c712162924067828719fe338433d8cfc8023145c19592f5194a326c20887ad0021006600180050dfa1c0c34b80190006001c36286af0d5a1b0c3638d2300f24bd467c8ca1050e17ec00f40198006001437e87030d2e000c69286c50d5a1b0c3588d231a26145c52f85e701960d9a008c5e706cd003e2f38e0c8007001c008828d0006006436186c70d9200bc49e4003803200440038003050e335469186af0d5a1b0c68985ff015d000e36386c9005e04b43818005001e0b7401780190022001c38286c50d5e1bf436186c70822000c54e9563050e425c95d8aa0801f1b0c00c802f0f22004400380050d8a1abc3638703050e00cc00780350072027c6478c950b96026484b810318924aec33f866b01e23ef464f82d7008100e600380110e0a1bf436387030d92104406f92f51976)) (q (ReplayFast.packedGroup 6 0x12c4684400d8862004400c800d003a0104006801100320264049801d004e02f401d86b914c63d9c0188028804f006404c86b90126464a00ec01901321ae4049800704ce464a006c02f00221414003800d01f600741339590803b004401792b90a060ffc28280fb0056006404c800d015a1ad4ac880bd003a011c013800f27a9011e00c801100763ddc8a580310529007615890c0801b00bc00c8057008e00d4006805900ba001c217840f07fe026447e8431009222140498071003a14dc978401d89a642cc00e4047808e01c421840478032000c1ba86b9013100be00c802e8073004400c8427007100560088019002a00e6281802f8d6e0262012c44d0033011c019802f007e379c00c8047008600bc207803f001e1c0401281290a0a386c9bd40258032011c03b8033005e00e420780070e021bfc0128f37009a0f1c16e4047886200e600c83ff081e006c01f80070e02025c01c808f04ce47fc1e588ff1c9e29b490e850501f624d200cc701001e00fc00c4029803647ba00bc51f00e500560078015041d004e0098bb8802b02e40148017084e038c43c80151e5a00d2000c05300010116991800080870a1c000403d8316000201cc095000100ce1478000805f0a3400040298312000200bc001000e062421880eb002e1ae4000818910f244141d14017813a02d4a3940158006083c03180ba8027157c5df400f810e0002005c975006e0ef40bc808301b6029a000c0b7002601d401c800b1d8600042528ec5001e3aba000c00b1d86006c01c80b7018200548508043000100560058ec301161ae400d8039016e03041d08f051f66000600080811d89002e04586b900fa00e4009807500da00e403e801b01361c0404586b700f200fc06080b7008e002c014801709de1bfc009802f085e01dc00a40298a3e342200ac075007e0054706804b007a011487980cb00be19ac037805b05020a1406182bd016600ca00bc079001613bc04586b701361c0400d807d0072004c03a802f008e02dc0608427002e54440ad831700520054760402980fa00e4025802921e600f200ac07b002900a603e80391c1a012c01e84a108d64f74065921120ee00a200bc01300ea109c03c800b09de022c35b809b0e02030403e801b007200bc05b803f017a02c405f826720a6116c2358479064e005c15a812d00d246c418b802307662432034c08b0d6e026c380803d005e14b46cc8335079a01a439a87390e821dfc0468daf1b3a532c6d84079801613bc017803f00f2066461396172479002e04586b701361c0401c801300ea02dc01f80a11d8657ac00585028143022c35b809b0e02006c03e8039002601d401780b7018200fcaf580070a0a140c0058267242a43342138e3d1d8e34e49c0848880db128c1ba406b812e1692009c039003612b40178047018200fc03e8f8101420324009893300d601b45c58605172101b601f807d00261aa2035c3e310f5004e060801b095a0284064806b005e02dc0098e410c62428402180010bd201b471f404380860c0a035c01b095a3e04ac480c1016e01f40358121014200bc7528e331d463a9c6fb8ea902d219e44c740a1816e38341db808b0d720e8400d80b71e0a026c37f84ad008e030401f8475086201dc065805b0cd60c0405083c90cc9032e7828e4b00b5032605b8e0c818f12b4214406b80d64632062d0b32105030e14082850ce901168ff8267242a3f1401e402f80fa006c04586b9008a030c05b83a307420754782802f274d030e85980d8808b006c03e804521662142022c0c301161ae400d8039008e02dc06083a107463c148d881d5008a0a4c3c38116808b011412d40c380fa3d6c05b8c030036030479a808b0d72414c071908320b20e8a023c08b0d6a573415c4029a3fe51d4023401d805200741e04039aad200e2060d019007102e605c80388177408c01c40b79e8200e205ad4ad007102be8ef80388157461c01c40a98de600e2051d08d0071027e7ba8038813b3e2c01c409b9e7200e204cc7af0071025e38b8038812b1bc401c40938dba00e2048c6db0071023e38a803881171be401c408987863072043c3950071021605383bd156102062f48e0c80f726047068f73130901d601c80751f021becab4820f093238da03ac03900f635840af956900ea02046fc816b1d79020601c945d1d5901d603d8d6100ea38da03dc039007e01ec71b815f1d7a05a40b78df91bb203e4ac0800328ba55e203ec6fb007101ee01c86fb203901d60b98ebc80e302fc05a80c1094601c2031ceab03b6018a037c33300dd01ce07e935c80e33f14006406f807e083c1c8812d1b8d01b676285891d91012e4c2855f12f1004601f937b00721c043d786b71e72004401c8555072a0e3401f850100ae156438080030f5e1ae435a86d900da109c5be80ad009601bc19088d524721294129906280df063c107826723fe0f2c0ad84770976008c03d83a100fa12bc7828e8b0abe4eba036c431223a0a342c040118a063e9c0368011085e44742c0406d80721c0479c4011851a10ba006c00d002101ae05e8f8c80cf0fbc2e98464809f3d2403340058aba157c00240339c7a38fc33d8e28804f0cc40194003807e009c027800280672984ac883a6804f025c36d9487006600fca2e80270005019e2d2831b00c5019602a803c8097103c0058a7d0016) (q (ReplayFast.packedGroup 4 0x3724003c1fb03ea270a002c005003608f2002d39b00020eac05380050fce202c1d98051015e001c28f89f6800f00041d580a700a20ecc1ad922f1ac60fa4057815f000627dc2ae80c70b1d000e02a80a90e02000a002c3ab000a02bc0284005a0be0eac9af80510766001c7898341000a209c78993b513fa1934a2a855d0abe002421a80650e0202a2004d40f298227ec0168b10800b00041d986d5014e0d048a193b513f20d5c386870f000a0edc4f788ab086a019a003c0010756029c28f8051015e0f92001c09102ee007a000c0190146003c00380b50d72024c2aa8019002a0c6c0359169000600048568fb3007e03cc1d44003800e155400a9169016a1ae400c831b00d6009474e900b11ad00064038015000e0094017919b001e109c05a86b90126027c05c855500d6000c01f88c901e6097c000829500520a7a001c015000e0094017919b001e109c8d984cf0aaa000c05c92b900320c6c035803f01e604a4030804f24824dea003c00d002200bc282850307fe4ae4003803d007e4f5447f4007801a00cc00c8099012600e43188007008a1394a7e400780320264049863100060484006803f008642840038e8b1c59001e00c8099012618c4850800700060484008802f0a0a4ae4006803d007e4f5401a80430072383400980090112) (ReplayFast.packedGroup 3 0x1f80010756000a000c00101564db2001c00101560142000c00f000200fc01180a500fe000601f80010006008400240038002000c002815f0036002a001c001000a00340578003002e4d12001c00d015e4d7400480050002057c1ad8975000e1b5400191a6801b001400092a52689000e2ae855f00050026000800502be006c01b4005801202bc01f800526d900260008005007e4d7400d8009001a147c003815f041e04b46e6400d8002021457340098002057c004801b018a001401f935d025a4d1428f80071b990026002803f00024d740af812d041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34928 : (runProg 6 (evenMask 217) (s34928,get4 s34928 0) p34928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,(R (R Z4989 u78 78) u96 96),Z780,Z780⟩,⟨(R u100 Z1741 100),(R Z5793 u43 43),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7261 u108 108),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z5241 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1972,Z6054,Z1972,Z1972⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7598 u99 99),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4734 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5399,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6574 u99 99),Z2180,Z2180⟩,⟨(R u126 Z3202 126),(R (R Z7851 u108 108) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z577,(R Z4873 u43 43),Z577,Z577⟩,⟨Z1391,(R Z5626 u96 96),Z1391,Z1391⟩,⟨(R Z2452 u127 127),Z6889,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5021 u43 43) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5817,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R Z4103 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z6154 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R (R Z7734 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z480,Z4774,Z480,Z480⟩,⟨(R u84 Z1221 84),(R (R Z5434 u43 43) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2258,(R Z6690 u108 108),Z2258,Z2258⟩,Z3321⟩,⟨⟨(R Z625 u29 29),Z4901,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5643 u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2501 u108 108),(R Z6961 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R Z5042 u78 78),Z895,Z895⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,⟨(R u126 Z2815 126),Z7456,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4442 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1084 30),(R Z5342 u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2062 100),(R Z6362 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7763 u28 28) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4800 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1288,Z5486,Z1288,Z1288⟩,⟨Z2336,(R Z6762 u116 116),Z2336,Z2336⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R Z4937 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5738,Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R Z7051 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z5198,Z935,Z935⟩,⟨Z1931,Z5970,Z1931,Z1931⟩,⟨Z2855,(R Z7512 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),(R Z4602 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5378,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z6494 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7809,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4853,Z547,Z547⟩,⟨(R Z1364 u28 28),(R (R Z5608 u43 43) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,(R Z6843 u28 28),Z2409,Z2409⟩,Z3424⟩,⟨⟨(R u71 Z746 71),(R Z4959 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5773 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z7192 u28 28),Z2611,Z2611⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R Z5007 u78 78),Z802,Z802⟩,⟨(R u100 Z1750 100),(R Z5799 u43 43),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2671,(R (R Z7288 u108 108) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z269,(R Z4046 u127 127),Z269,Z269⟩,⟨(R u84 Z1007 84),(R Z5245 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1976,Z6078,Z1976,Z1976⟩,⟨Z2908,(R Z7613 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z431 65),(R Z4740 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5403,Z1182,Z1182⟩,⟨Z2187,(R Z6602 u99 99),Z2187,Z2187⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z584,Z4883,Z584,Z584⟩,⟨Z1423,(R Z5630 u96 96),Z1423,Z1423⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5025 u43 43) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),Z5829,(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2766 u125 125),(R Z7434 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4226,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),Z5310,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),Z6202,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7740 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4783 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1235,(R Z5438 u96 96),Z1235,Z1235⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6710 u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3333⟩,⟨⟨(R u93 Z644 93),(R (R Z4924 u78 78) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5647 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2505 u108 108),(R Z6993 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R (R Z5046 u78 78) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,Z5860,Z1908,Z1908⟩,⟨Z2825,(R Z7464 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4451 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1093 30),(R Z5346 u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2070,(R Z6394 u116 116),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z526,Z4811,Z526,Z526⟩,⟨Z1316,Z5496,Z1316,Z1316⟩,⟨(R Z2345 u125 125),(R Z6789 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3380⟩,⟨⟨(R u7 Z716 7),(R (R Z4943 u43 43) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),(R Z5754 u43 43),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2560,Z7073,Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z942 u20 20),Z5203,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5990 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2864,(R Z7563 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4619 u43 43) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5382 u43 43),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6522,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7820 u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4861,Z553,Z553⟩,⟨Z1372,(R Z5613 u96 96),Z1372,Z1372⟩,⟨(R Z2426 u43 43),(R Z6852 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3430⟩,⟨⟨Z754,(R Z4963 u78 78),Z754,Z754⟩,⟨Z1712,(R Z5778 u127 127),Z1712,Z1712⟩,⟨Z2620,(R Z7200 u116 116),Z2620,Z2620⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z5012 u43 43) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u100 Z1754 100),(R Z5805 u43 43),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2719,(R Z7351 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z286,(R (R Z4069 u78 78) u96 96),Z286,Z286⟩,⟨(R u84 Z1017 84),Z5272,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6118,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z7627 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z453,(R Z4744 u78 78),Z453,Z453⟩,⟨(R Z1203 u20 20),Z5409,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6634 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z594 u108 108),Z4887,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5635 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6897 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5032 u78 78),Z864,Z864⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),Z5841,(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2771 u125 125),Z7443,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4263 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1067 93),Z5317,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2044,(R Z6254 u28 28),Z2044,Z2044⟩,⟨(R u121 Z2952 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4790 u43 43),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5442 u96 96) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R u30 Z655 30),(R Z4929 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5652 u96 96) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6998 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R Z5050 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u69 69),Z5866,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2832,(R Z7479 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),(R Z4462 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5350 u96 96),Z1114,Z1114⟩,⟨(R u100 Z2075 100),Z6426,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3022 57),(R Z7785 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,(R Z4831 u96 96),Z535,Z535⟩,⟨(R Z1336 u94 94),Z5506,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),(R Z6804 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R Z4947 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 Z1620 30),(R Z5758 u43 43),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2584 u58 58),(R Z7080 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3982,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z947 84),(R Z5207 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1955,(R Z6014 u108 108),Z1955,Z1955⟩,⟨(R Z2875 u127 127),(R Z7589 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5387 u43 43),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,(R Z6538 u28 28),Z2140,Z2140⟩,⟨Z3104,(R (R Z7830 u99 99) u116 116),Z3104,Z3104⟩⟩,⟨⟨Z561,Z4865,Z561,Z561⟩,⟨Z1379,(R (R Z5617 u43 43) u96 96),Z1379,Z1379⟩,⟨Z2432,(R Z6876 u116 116),Z2432,Z2432⟩,Z3445⟩,⟨⟨Z769,(R (R Z4981 u78 78) u96 96),Z769,Z769⟩,⟨Z1731,(R Z5782 u127 127),Z1731,Z1731⟩,⟨Z2635,(R Z7223 u108 108),Z2635,Z2635⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5017 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5810 u43 43) u127 127),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7393 u108 108) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z4086 u43 43) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5284 u43 43) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6138,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u116 116),(R Z7633 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z462,(R Z4748 u78 78),Z462,Z462⟩,⟨(R u84 Z1209 84),Z5415,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6650 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z598 u108 108),Z4892,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u93 Z1484 93),(R Z5639 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2488,(R Z6922 u28 28),Z2488,Z2488⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z5038 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5846 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R (R Z7449 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1078 30),Z5324,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2057 100),(R Z6334 u108 108),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2957 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,Z4795,Z499,Z499⟩,⟨(R u121 Z1276 121),(R Z5475 u43 43),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,(R Z6754 u28 28),Z2325,Z2325⟩,Z3355⟩,⟨⟨Z663,(R Z4933 u78 78),Z663,Z663⟩,⟨Z1558,(R Z5718 u43 43),Z1558,Z1558⟩,⟨(R u121 Z2541 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R Z5054 u78 78),Z910,Z910⟩,⟨(R Z1923 u69 69),(R Z5871 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2843,(R (R Z7484 u108 108) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z344 7),Z4578,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z5371,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6442 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),(R (R Z7792 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z543,(R Z4835 u96 96),Z543,Z543⟩,⟨(R Z1340 u94 94),(R Z5603 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),Z6834,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨(R u71 Z739 71),(R (R Z4951 u78 78) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z7132 u28 28),Z2605,Z2605⟩,Z3674⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z3998 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z958,(R Z5237 u96 96),Z958,Z958⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨Z2884,(R (R Z7593 u28 28) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R Z4690 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5392,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6554 u28 28) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7844 u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4869 u43 43),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1387,(R (R Z5621 u43 43) u96 96),Z1387,Z1387⟩,⟨(R Z2448 u127 127),Z6885,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3469⟩,⟨⟨Z774,(R (R Z4985 u78 78) u96 96),Z774,Z774⟩,⟨(R Z1735 u36 36),(R Z5787 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7252 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R (R (R Z4990 u78 78) u96 96) u127 127),Z782,Z782⟩,⟨Z1743,(R Z5794 u43 43),Z1743,Z1743⟩,⟨(R Z2665 u99 99),Z7262,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R u84 Z1001 84),(R Z5242 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1973,Z6058,Z1973,Z1973⟩,⟨(R (R Z2900 u54 54) u64 64),Z7602,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4735 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5400,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u108 108),(R Z6586 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7852 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z578,(R Z4874 u43 43),Z578,Z578⟩,⟨Z1392,(R Z5627 u96 96),Z1392,Z1392⟩,⟨(R Z2453 u127 127),Z6890,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5022 u43 43) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5818,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2758,Z7418,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z305 7),(R Z4107 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1049 u29 29),Z5304,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2012 71),(R Z6162 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R Z7736 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4775 u43 43),Z481,Z481⟩,⟨Z1224,(R Z5435 u96 96),Z1224,Z1224⟩,⟨Z2261,(R (R Z6694 u108 108) u116 116),Z2261,Z2261⟩,Z3322⟩,⟨⟨(R u93 Z637 93),(R Z4903 u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5644 u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2502 u108 108),(R Z6972 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R Z5043 u78 78),Z897,Z897⟩,⟨Z1902,(R Z5856 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z7457 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4443 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1087 30),(R (R Z5343 u43 43) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2067 100),(R Z6374 u99 99),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z522,Z4803,Z522,Z522⟩,⟨Z1296,Z5488,Z1296,Z1296⟩,⟨Z2339,(R Z6769 u28 28),Z2339,Z2339⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R (R Z4939 u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),(R Z5742 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2550 121),(R Z7058 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z938 u20 20),Z5200,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨Z2857,(R (R Z7527 u28 28) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R Z4610 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5379,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z6506 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z7812 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨(R Z1365 u28 28),(R Z5610 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,(R (R Z6844 u28 28) u108 108),Z2411,Z2411⟩,Z3425⟩,⟨⟨(R u71 Z748 71),(R Z4960 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5774,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z7193,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z5008 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u100 Z1751 100),(R Z5800 u43 43),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2677,(R Z7297 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z270,(R Z4057 u78 78),Z270,Z270⟩,⟨(R u84 Z1008 84),(R (R Z5246 u96 96) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z6094 u116 116),Z1977,Z1977⟩,⟨Z2912,(R Z7615 u99 99),Z2912,Z2912⟩⟩,⟨⟨Z436,(R Z4741 u78 78),Z436,Z436⟩,⟨Z1184,Z5405,Z1184,Z1184⟩,⟨(R Z2188 u108 108),Z6606,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3231⟩,⟨⟨Z586,Z4884,Z586,Z586⟩,⟨(R u84 Z1428 84),(R Z5632 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2463,(R Z6894 u99 99),Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),(R (R Z5026 u43 43) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),(R Z5837 u127 127),(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨(R Z2767 u125 125),Z7439,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4246,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R Z5311 u127 127),Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R Z6218 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7742 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z488 u78 78),Z4784,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5439 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,Z3335⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4926 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5648 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2506 u108 108),(R Z6995 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z5047 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1909,(R Z5861 u127 127),Z1909,Z1909⟩,⟨Z2826,Z7465,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),(R Z4455 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5347 u96 96),Z1103,Z1103⟩,⟨Z2072,Z6398,Z2072,Z2072⟩,⟨Z3018,(R (R Z7768 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z529,(R Z4827 u96 96),Z529,Z529⟩,⟨Z1317,Z5497,Z1317,Z1317⟩,⟨(R Z2346 u125 125),Z6790,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R Z4944 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5755 u43 43),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2576,Z7077,Z2576,Z2576⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3885,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z943,Z5204,Z943,Z943⟩,⟨Z1951,Z5998,Z1951,Z1951⟩,⟨(R Z2872 u127 127),(R Z7568 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4638,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z5383 u43 43),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6526 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7825 u99 99) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4862,Z555,Z555⟩,⟨Z1373,(R Z5614 u96 96),Z1373,Z1373⟩,⟨Z2428,Z6853,Z2428,Z2428⟩,Z3437⟩,⟨⟨Z758,(R Z4964 u78 78),Z758,Z758⟩,⟨Z1718,Z5779,Z1718,Z1718⟩,⟨Z2623,(R Z7211 u108 108),Z2623,Z2623⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R Z5014 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1755,(R (R Z5806 u43 43) u127 127),Z1755,Z1755⟩,⟨Z2735,(R (R Z7358 u28 28) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z289,(R (R Z4070 u78 78) u96 96),Z289,Z289⟩,⟨(R (R u84 Z1018 84) u116 116),Z5275,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6122,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2924,(R (R Z7628 u108 108) u116 116),Z2924,Z2924⟩⟩,⟨⟨Z456,(R Z4745 u78 78),Z456,Z456⟩,⟨(R Z1204 u20 20),Z5410,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6638 u99 99) u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z595 u108 108),(R Z4888 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5636 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6898,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z5033 u78 78),Z882,Z882⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5842 u127 127),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u126 Z2800 126),(R Z7444 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4278 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1072 u69 69),Z5321,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2052 u36 36),(R Z6286 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4792,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5464 u43 43),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6744 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3351⟩,⟨⟨Z657,(R Z4930 u78 78),Z657,Z657⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5708 u43 43),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z5051 u78 78),Z907,Z907⟩,⟨(R Z1920 u69 69),(R Z5867 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2834,(R Z7481 u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),(R Z4463 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R (R Z5351 u96 96) u127 127),Z1118,Z1118⟩,⟨Z2080,Z6430,Z2080,Z2080⟩,⟨(R u57 Z3029 57),(R Z7787 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z538,(R Z4832 u96 96),Z538,Z538⟩,⟨(R Z1337 u94 94),(R Z5508 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6808 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩,⟨⟨(R u7 Z725 7),(R Z4948 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5759 u43 43),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7097 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3986,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),(R Z5209 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R Z2876 u127 127),(R (R Z7590 u28 28) u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4670 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5388 u43 43),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z6542 u28 28) u99 99),Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7831 u99 99),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z564,Z4866,Z564,Z564⟩,⟨Z1384,(R (R Z5618 u43 43) u96 96),Z1384,Z1384⟩,⟨Z2434,(R (R Z6879 u108 108) u116 116),Z2434,Z2434⟩,Z3446⟩,⟨⟨Z770,(R (R (R Z4982 u43 43) u78 78) u96 96),Z770,Z770⟩,⟨Z1732,Z5783,Z1732,Z1732⟩,⟨Z2637,Z7224,Z2637,Z2637⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5018 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5814 u43 43),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7404 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4094 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5290,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6142 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2928,(R (R Z7683 u108 108) u116 116),Z2928,Z2928⟩⟩,⟨⟨Z469,(R Z4749 u78 78),Z469,Z469⟩,⟨Z1212,(R Z5416 u127 127),Z1212,Z1212⟩,⟨(R Z2241 u99 99),Z6662,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z599,(R Z4893 u127 127),Z599,Z599⟩,⟨(R u93 Z1485 93),(R Z5640 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2489,(R Z6928 u108 108),Z2489,Z2489⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5039 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z5850,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R Z7450 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4430 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z5325,Z1079,Z1079⟩,⟨Z2058,(R Z6342 u116 116),Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R Z7756 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,Z4796,Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5476 u43 43),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z6755,Z2330,Z2330⟩,Z3357⟩,⟨⟨(R u30 Z666 30),(R Z4934 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1559,(R Z5720 u43 43),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z7038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R (R Z5055 u78 78) u127 127),Z915,Z915⟩,⟨Z1924,(R Z5872 u127 127),Z1924,Z1924⟩,⟨Z2848,(R Z7486 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4582,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),(R Z5373 u43 43),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z6446,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z7796 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z544,(R Z4836 u96 96),Z544,Z544⟩,⟨Z1341,(R Z5604 u96 96),Z1341,Z1341⟩,⟨(R Z2396 u78 78),(R Z6837 u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3415⟩,⟨⟨(R u71 Z740 71),(R (R Z4953 u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R Z5238 u43 43) u96 96),Z969,Z969⟩,⟨Z1965,Z6038,Z1965,Z1965⟩,⟨Z2885,(R Z7594 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5393,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6558 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7846 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z573,(R Z4870 u43 43),Z573,Z573⟩,⟨Z1388,(R (R Z5622 u43 43) u96 96),Z1388,Z1388⟩,⟨Z2449,Z6886,Z2449,Z2449⟩,Z3470⟩,⟨⟨Z777,(R (R Z4986 u78 78) u96 96),Z777,Z777⟩,⟨(R Z1736 u36 36),(R Z5788 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2661 u116 116),(R (R Z7253 u28 28) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z5003 u43 43) u78 78),Z783,Z783⟩,⟨Z1746,(R Z5796 u43 43),Z1746,Z1746⟩,⟨Z2667,(R Z7263 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z267,Z4038,Z267,Z267⟩,⟨(R u84 Z1002 84),(R Z5243 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1974,(R Z6062 u28 28),Z1974,Z1974⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7603 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4736 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5401,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u108 108),Z6590,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3205 126)⟩,⟨⟨Z580,(R (R Z4875 u43 43) u127 127),Z580,Z580⟩,⟨Z1393,(R Z5628 u96 96),Z1393,Z1393⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5023 u43 43) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z5825,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2761,(R Z7419 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R Z4114 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1051 93),Z5305,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2013 71),Z6166,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,Z4777,Z482,Z482⟩,⟨(R u84 Z1227 84),(R Z5436 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6698 u108 108),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3323⟩,⟨⟨Z638,(R Z4921 u78 78),Z638,Z638⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5645 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2503 u108 108),(R Z6990 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R Z5044 u78 78),Z899,Z899⟩,⟨Z1903,Z5857,Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z7458,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4447 u96 96),Z334,Z334⟩,⟨Z1088,(R Z5344 u96 96),Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z6378,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z523,(R Z4804 u43 43),Z523,Z523⟩,⟨(R u30 Z1305 30),Z5492,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2342 u125 125),(R Z6783 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R Z4941 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u29 29),Z5744,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2551 121),(R Z7064 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3882,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5201,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5978,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2858,(R Z7561 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R Z4614 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R (R Z7813 u108 108) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z550,Z4857,Z550,Z550⟩,⟨Z1369,(R Z5611 u96 96),Z1369,Z1369⟩,⟨(R Z2423 u43 43),(R Z6845 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3427⟩,⟨⟨(R u71 Z749 71),(R Z4961 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5776,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7198 u108 108),Z2613,Z2613⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u78 78),(R Z5009 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1752 100),(R Z5802 u43 43),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7303 u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z271,(R Z4058 u78 78),Z271,Z271⟩,⟨(R u84 Z1010 84),(R Z5268 u43 43),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6098,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,(R Z7625 u116 116),Z2913,Z2913⟩⟩,⟨⟨Z440,(R (R Z4742 u43 43) u78 78),Z440,Z440⟩,⟨Z1191,Z5406,Z1191,Z1191⟩,⟨Z2228,Z6618,Z2228,Z2228⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z589,Z4885,Z589,Z589⟩,⟨(R u84 Z1429 84),(R Z5633 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z5027 u43 43) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),Z5838,(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨(R Z2769 u125 125),(R Z7440 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4261 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1058 93),(R Z5312 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2030,(R Z6226 u116 116),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z7743 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4786 u96 96),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u57 Z1251 57),(R Z5440 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,Z6731,Z2310,Z2310⟩,Z3337⟩,⟨⟨Z653,(R Z4927 u78 78),Z653,Z653⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5650 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z5048 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1911,(R Z5862 u127 127),Z1911,Z1911⟩,⟨Z2827,(R (R Z7470 u99 99) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),(R Z4458 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z5348 u96 96),Z1105,Z1105⟩,⟨(R u100 Z2073 100),(R Z6410 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3019 57),(R (R Z7780 u99 99) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,(R Z4828 u96 96),Z531,Z531⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨(R Z2347 u125 125),(R Z6791 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z4945 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1608 30),(R Z5756 u43 43),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7078 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3895,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z944 84),Z5205,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1952,(R Z6002 u99 99),Z1952,Z1952⟩,⟨(R Z2873 u127 127),(R Z7578 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5384 u43 43),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6530,Z2131,Z2131⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7826 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4863,Z557,Z557⟩,⟨Z1375,(R Z5615 u96 96),Z1375,Z1375⟩,⟨Z2429,(R Z6854 u116 116),Z2429,Z2429⟩,Z3441⟩,⟨⟨Z761,(R (R Z4965 u78 78) u127 127),Z761,Z761⟩,⟨Z1720,Z5780,Z1720,Z1720⟩,⟨Z2632,(R Z7213 u116 116),Z2632,Z2632⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5015 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1756,(R Z5808 u43 43),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7359 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R (R Z4071 u78 78) u96 96),Z292,Z292⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5276 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6126,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u116 116),(R Z7630 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z459,(R Z4746 u78 78),Z459,Z459⟩,⟨(R Z1205 u20 20),(R Z5411 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2238 u108 108),(R Z6642 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z596 u108 108),Z4889,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),(R (R Z5637 u96 96) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6899 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z5036 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,⟨(R u126 Z2803 126),(R (R Z7446 u28 28) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨(R Z2053 u36 36),(R Z6310 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4793,Z493,Z493⟩,⟨(R u121 Z1271 121),Z5470,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6746 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u30 Z658 30),(R Z4931 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5712,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7007 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R Z5052 u78 78),Z908,Z908⟩,⟨(R Z1921 u69 69),(R Z5868 u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2836,Z7482,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4466 u96 96) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z5368,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z6434 u108 108),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7788,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4833 u96 96),Z540,Z540⟩,⟨Z1338,(R (R Z5599 u43 43) u96 96),Z1338,Z1338⟩,⟨(R u126 Z2386 126),(R Z6814 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R Z4949 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5760 u43 43) u127 127),Z1659,Z1659⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7114 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3990,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z950 84),Z5220,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1959,(R Z6022 u116 116),Z1959,Z1959⟩,⟨(R Z2877 u127 127),(R Z7591 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4682,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5389 u43 43) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z6546 u28 28),Z2151,Z2151⟩,⟨(R Z3119 u116 116),Z7834,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4867 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1385,(R (R Z5619 u43 43) u96 96),Z1385,Z1385⟩,⟨Z2438,(R Z6883 u116 116),Z2438,Z2438⟩,Z3447⟩,⟨⟨Z771,(R (R Z4983 u78 78) u96 96),Z771,Z771⟩,⟨(R Z1733 u36 36),(R Z5785 u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2652,(R Z7246 u116 116),Z2652,Z2652⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5019 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5815 u43 43) u127 127),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2745 u61 61),(R Z7407 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4099 u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6146,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u116 116),(R Z7727 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z470,(R (R Z4750 u78 78) u127 127),Z470,Z470⟩,⟨(R u84 Z1215 84),(R Z5432 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,(R Z6666 u116 116),Z2254,Z2254⟩,Z3317⟩,⟨⟨(R Z620 u29 29),Z4895,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),(R Z5641 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2495,(R Z6936 u28 28),Z2495,Z2495⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z5040 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z5851 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2812 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4434 u43 43) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1081 30),(R Z5326 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2059,Z6350,Z2059,Z2059⟩,⟨(R u121 Z2962 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4797,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5479 u43 43),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2332,(R Z6760 u108 108),Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u30 Z669 30),(R Z4935 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1560,(R Z5722 u43 43),Z1560,Z1560⟩,⟨(R u121 Z2544 121),(R Z7043 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R Z5056 u78 78) u127 127),Z917,Z917⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨Z2852,(R Z7491 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z362 71),(R Z4594 u43 43),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z5376,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6486 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z7799 u99 99) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,(R (R Z4837 u96 96) u127 127),Z545,Z545⟩,⟨Z1358,(R Z5605 u96 96),Z1358,Z1358⟩,⟨Z2401,(R Z6839 u28 28),Z2401,Z2401⟩,Z3420⟩,⟨⟨(R u71 Z742 71),(R Z4956 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z7164,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4014 u43 43),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R Z5239 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1966,Z6042,Z1966,Z1966⟩,⟨Z2888,(R (R Z7595 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4706 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5394,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6562 u28 28) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R Z7848 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,(R Z4871 u43 43),Z574,Z574⟩,⟨Z1389,(R (R Z5623 u43 43) u96 96),Z1389,Z1389⟩,⟨(R Z2450 u127 127),Z6887,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3471⟩,⟨⟨Z778,(R (R Z4987 u78 78) u96 96),Z778,Z778⟩,⟨(R u100 Z1739 100),(R Z5790 u43 43),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7254 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,(R Z5005 u78 78),Z791,Z791⟩,⟨(R u100 Z1749 100),(R Z5797 u43 43),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,(R Z7268 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z268,Z4042,Z268,Z268⟩,⟨(R u84 Z1004 84),(R Z5244 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1975,(R Z6074 u99 99),Z1975,Z1975⟩,⟨(R (R Z2904 u54 54) u64 64),Z7604,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4738 u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5402 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u108 108),(R Z6594 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3207 126)⟩,⟨⟨Z583,Z4877,Z583,Z583⟩,⟨(R u84 Z1422 84),(R Z5629 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2459,Z6892,Z2459,Z2459⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z5024 u43 43) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1857 100),(R Z5827 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2764,(R Z7421 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z314 7),Z4190,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z5307,Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4782,Z486,Z486⟩,⟨(R Z1232 u96 96),(R Z5437 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6702 u116 116),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3326⟩,⟨⟨(R u93 Z641 93),(R Z4922 u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5646 u96 96) u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2504,(R Z6992 u28 28),Z2504,Z2504⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5045 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨Z2821,Z7463,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z335 7),(R Z4450 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),(R Z5345 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2069 100),(R Z6386 u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z525,Z4806,Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),Z5494,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),Z6784,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3378⟩,⟨⟨(R u7 Z714 7),(R Z4942 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),Z5750,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2556,(R Z7072 u28 28),Z2556,Z2556⟩,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3883,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z941 u20 20),Z5202,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5986,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,(R (R Z7562 u108 108) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4618 u43 43) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5381 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z6518 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7818 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z551,(R Z4859 u43 43),Z551,Z551⟩,⟨Z1370,(R Z5612 u96 96),Z1370,Z1370⟩,⟨Z2425,(R (R Z6846 u28 28) u116 116),Z2425,Z2425⟩,Z3428⟩,⟨⟨(R u71 Z751 71),(R Z4962 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1706 u99 99),Z5777,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2619,Z7199,Z2619,Z2619⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z5011 u78 78) u127 127),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u100 Z1753 100),(R Z5804 u43 43),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7322 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z285,(R Z4059 u78 78),Z285,Z285⟩,⟨(R u84 Z1013 84),Z5270,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z6114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z7626,Z2914,Z2914⟩⟩,⟨⟨Z452,(R Z4743 u78 78),Z452,Z452⟩,⟨Z1197,(R Z5407 u127 127),Z1197,Z1197⟩,⟨Z2234,(R Z6622 u116 116),Z2234,Z2234⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z593,Z4886,Z593,Z593⟩,⟨Z1430,(R Z5634 u96 96),Z1430,Z1430⟩,⟨(R (R Z2475 u46 46) u64 64),Z6896,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z5031 u78 78),Z859,Z859⟩,⟨(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),Z5840,(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2770 u125 125),(R Z7442 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4262 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1064 93),(R Z5314 u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2038,Z6234,Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z490,Z4789,Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5441 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6733,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z654,(R (R Z4928 u43 43) u78 78),Z654,Z654⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5651 u96 96) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2509 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R Z5049 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1914,Z5864,Z1914,Z1914⟩,⟨Z2830,(R Z7475 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),(R Z4461 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5349 u96 96),Z1108,Z1108⟩,⟨(R u100 Z2074 100),(R Z6422 u99 99),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3020 57),(R Z7781 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z532,(R (R Z4829 u43 43) u96 96),Z532,Z532⟩,⟨Z1328,(R Z5502 u127 127),Z1328,Z1328⟩,⟨(R u126 Z2377 126),(R Z6802 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩,⟨⟨(R u7 Z722 7),(R Z4946 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5757 u43 43),Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z7079,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3974 u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z945 84),Z5206,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨Z2874,(R Z7588 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z386,Z4662,Z386,Z386⟩,⟨(R u7 Z1146 7),(R Z5385 u43 43),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6534 u28 28),Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7828 u99 99) u108 108) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4864,Z559,Z559⟩,⟨Z1376,(R (R Z5616 u96 96) u127 127),Z1376,Z1376⟩,⟨Z2431,(R Z6859 u108 108),Z2431,Z2431⟩,Z3443⟩,⟨⟨Z768,(R (R Z4980 u78 78) u96 96),Z768,Z768⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2634,(R Z7217 u28 28),Z2634,Z2634⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5016 u78 78),Z811,Z811⟩,⟨Z1757,(R Z5809 u43 43),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7373 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4082 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5283 u43 43),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u116 116),Z7631,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z461,(R Z4747 u78 78),Z461,Z461⟩,⟨(R Z1207 u20 20),(R Z5414 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z6646 u99 99) u116 116),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z597 u108 108),Z4891,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1443 u96 96),(R Z5638 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2482,Z6900,Z2482,Z2482⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z886 u20 20),(R Z5037 u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u126 Z2806 126),(R Z7448 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z5323,Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z6318,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z496,Z4794,Z496,Z496⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5471,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2323,Z6749,Z2323,Z2323⟩,Z3353⟩,⟨⟨(R u30 Z660 30),(R Z4932 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z7031 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R Z5053 u78 78) u127 127),Z909,Z909⟩,⟨(R Z1922 u69 69),Z5869,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2838,(R Z7483 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),(R Z4554 u43 43),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z5370,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6438,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7791 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z541,(R Z4834 u96 96),Z541,Z541⟩,⟨(R Z1339 u94 94),(R Z5602 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2388 126),Z6815,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3412⟩,⟨⟨(R u71 Z736 71),(R Z4950 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z7124 u108 108),Z2596,Z2596⟩,Z3672⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z3997 u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z952 84),(R Z5236 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1961,Z6026,Z1961,Z1961⟩,⟨Z2878,(R Z7592 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5391,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6550 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u108 108),(R Z7839 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4868 u43 43),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1386,(R (R Z5620 u43 43) u96 96),Z1386,Z1386⟩,⟨Z2440,Z6884,Z2440,Z2440⟩,Z3449⟩,⟨⟨Z773,(R (R Z4984 u78 78) u96 96),Z773,Z773⟩,⟨(R Z1734 u36 36),Z5786,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,(R Z7248 u28 28),Z2657,Z2657⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5020 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),(R (R Z5816 u43 43) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2749,(R Z7409 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4102 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z1044 u29 29),Z5298,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),Z6150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u116 116),(R (R Z7728 u108 108) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z476,(R Z4771 u96 96),Z476,Z476⟩,⟨(R u84 Z1220 84),(R Z5433 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2255,(R Z6682 u116 116),Z2255,Z2255⟩,Z3318⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨(R u93 Z1490 93),(R (R Z5642 u96 96) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2500,(R Z6942 u108 108),Z2500,Z2500⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z5041 u78 78) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,Z5854,Z1899,Z1899⟩,⟨(R u126 Z2813 126),(R Z7452 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4441 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5341 u96 96),Z1082,Z1082⟩,⟨(R u100 Z2061 100),Z6358,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2963 121),(R Z7762 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4798 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5480 u43 43) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2334,Z6761,Z2334,Z2334⟩,Z3372⟩,⟨⟨Z705,(R (R Z4936 u78 78) u127 127),Z705,Z705⟩,⟨Z1571,(R (R Z5724 u43 43) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R Z7049 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z5195 u96 96),Z932,Z932⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨Z2854,(R Z7502 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R Z4598 u43 43),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5377,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z7804 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,(R Z4850 u43 43),Z546,Z546⟩,⟨(R Z1363 u28 28),(R (R Z5607 u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z6842 u28 28),Z2404,Z2404⟩,Z3422⟩,⟨⟨(R u71 Z745 71),(R (R Z4957 u43 43) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R (R Z7168 u108 108) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4026,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R Z5240 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1971,Z6046,Z1971,Z1971⟩,⟨Z2897,(R Z7596 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),Z4722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5397,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z6566 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3201 126),(R (R Z7849 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,(R Z4872 u43 43),Z575,Z575⟩,⟨Z1390,(R (R (R Z5624 u43 43) u96 96) u127 127),Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z6888,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3472⟩,⟨⟨Z779,(R (R Z4988 u78 78) u96 96),Z779,Z779⟩,⟨(R u100 Z1740 100),(R Z5791 u43 43),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7255 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34928 ok34928)
