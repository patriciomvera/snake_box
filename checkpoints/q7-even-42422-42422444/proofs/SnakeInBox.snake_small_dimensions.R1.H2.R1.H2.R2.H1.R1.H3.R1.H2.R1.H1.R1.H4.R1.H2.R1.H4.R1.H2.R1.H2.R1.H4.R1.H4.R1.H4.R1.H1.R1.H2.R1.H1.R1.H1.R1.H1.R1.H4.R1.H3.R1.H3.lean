import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 6711476231) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 8855473082258443518004) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 6272586614173472079880) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 614411) (lf 3490145) (lf 614411) (lf 614411)) (node (lf 127005338443943) (lf 1053968763756265483) (lf 127005338443943) (lf 127005338443943)) (node (lf 15235375299) (lf 8855491099955487916090) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7453376395475658784780) (lf 1859683) (lf 1859683))) (node (node (lf 11879456905) (lf 837761898996252712) (lf 11879456905) (lf 11879456905)) (node (lf 26941055082509) (lf 6715425583125804515368) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 963886875201421396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 972870988335497242) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757994446984) (lf 1053941275965161483) (lf 118757994446984) (lf 118757994446984)) (node (lf 8855301943827363070096) (lf 8855301941074556616748) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1008921229322190992) (lf 1103469879971020826) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 972881984928333872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 112159514984524) (lf 10805813393) (lf 10805813393)) (node (lf 1564735) (lf 918834384642572342) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 7453376393276635529224) (lf 14832853197) (lf 14832853197))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782921) (lf 8855211860285916020764) (lf 2751782921) (lf 2751782921)) (node (lf 116561454579844) (lf 8855392024062220468288) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927719) (lf 7453232284685629177876) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 1035920280117379083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 8855274917277769089064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1103463281693196296) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 972874287273082912) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 100064887078966) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557187605) (lf 7822239241346715402292) (lf 3557187605) (lf 3557187605)) (node (lf 14698602707) (lf 87969185513504) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 7674755369545411149892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 1008923970718318603) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 963870382527004726) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195727) (lf 7453160222693544607756) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647199) (lf 98965375057927) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 819740898920677404) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035945575395639430) (lf 1053954470104891464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843817) (lf 972862191973908502) (lf 843817) (lf 843817))) (node (node (lf 14295408773) (lf 954857688331354156) (lf 14295408773) (lf 14295408773)) (node (lf 12819243183) (lf 7896125290236420390952) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 693631316683603980) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 7453340379872779288612) (lf 2007221) (lf 2007221))) (node (node (lf 10478020865789331144716) (lf 102263910334522) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638307581975) (lf 7896071253637961613364) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1103489672254357546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326235))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 123152013983755) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953567392) (lf 981886979388538938) (lf 12953567392) (lf 12953567392)) (node (lf 193520556818464) (lf 6272640659568023879692) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1187857) (lf 981870490002604060) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 8265006121918684200988) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979639883) (lf 1035947767908483144) (lf 58829979639883) (lf 58829979639883)) (node (lf 129758144512202) (lf 972888580253368342) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 118209782210711) (lf 864790093830291508) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 7084369473998944649260) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434569) (lf 1103469879568367636) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577716415) (lf 8191264187117543702566) (lf 16577716415) (lf 16577716415))) (node (node (lf 2214846487) (lf 1008911878976176192) (lf 2214846487) (lf 2214846487)) (node (lf 450601) (lf 8043699249423435006004) (lf 450601) (lf 450601)) (node (lf 8191327264458147414166) (lf 118760544362566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 35736342732817) (lf 126450682888203) (lf 35736342732817) (lf 35736342732817)) (node (lf 104466155389082) (lf 837769592960401462) (lf 104466155389082) (lf 104466155389082)) (node (lf 121510733373595) (lf 7453223270889304653832) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1663115) (lf 3359083) (lf 1663115) (lf 1663115)) (node (lf 8486285992611741450374) (lf 1080992560946429963) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530236715075) (lf 981890277923422272) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024067) (lf 6272568606372032331796) (lf 6913024067) (lf 6913024067))) (node (node (lf 14027202705) (lf 92368305455144) (lf 14027202705) (lf 14027202705)) (node (lf 11068316684945203691532) (lf 810740298614734888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 1035945568885309526) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7453367395972985421850) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 1080962875944468532) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 981879282807144492) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898653840) (lf 1103492969715548186) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 7674755358550294872112) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 1080976068271767563) (lf 123705863938193) (lf 123705863938193)) (node (lf 96111964126363120197550110) (lf 1008906378532159542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 972888579313844232) (lf 15101304989) (lf 15101304989))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 810733699665920028) (lf 26940786647049) (lf 26940786647049)) (node (lf 56629748359235) (lf 8634058116775067467840) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 7453340371076686266388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801187861) (lf 810742500255236140) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693858444) (lf 864783494143279144) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 1103475376321282056) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7453376406470775062560) (lf 2023669) (lf 2023669))) (node (node (lf 8043618171440365453450) (lf 1080963975456096310) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11363464594523139899412) (lf 819754094939258932) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 972888583474593862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 1035945568885194763) (lf 12013854883) (lf 12013854883)) (node (lf 12819292319) (lf 8634058111277509328950) (lf 12819292319) (lf 12819292319)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423))) (node (node (lf 1302673) (lf 774704900767711243) (lf 1302673) (lf 1302673)) (node (lf 96768366002312) (lf 8855256896282189807644) (lf 96768366002312) (lf 96768366002312)) (node (lf 4899528773) (lf 1008922871206674504) (lf 4899528773) (lf 4899528773)) (node (lf 827433) (lf 7453223278585886048278) (lf 827433) (lf 827433))) (node (node (lf 117110136283269) (lf 1008900880973791243) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 1035920280117870632) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1103475376589717516) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 972888581192892452) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 1053944576715079738) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015642742935) (lf 8486367063997741006900) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540282755446358086) (lf 1103489673596534846) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 1035951068926492768) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 1053944574500208698) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 7305676342096147333132) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957261) (lf 85771235917852) (lf 5435957261) (lf 5435957261)) (node (lf 129205167022243) (lf 8855301932278463594524) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1035951066443415624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 7010483408616565243930) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14563860629) (lf 918833285130780683) (lf 14563860629) (lf 14563860629)) (node (lf 132503030833321) (lf 8264961094718503436332) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 909808496844292116) (lf 62128917192781) (lf 62128917192781)) (node (lf 1818814) (lf 7453277332776530870314) (lf 1818814) (lf 1818814))) (node (node (lf 4228112411) (lf 1035933474257109003) (lf 4228112411) (lf 4228112411)) (node (lf 1405158271735988264) (lf 8634031088580233429044) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 9076798001593970114710) (lf 1103503968053215306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 131950455947336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4094124077) (lf 7527136373262611120182) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 972870987127537672) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42333143932933) (lf 3539307) (lf 42333143932933) (lf 42333143932933)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 1053947873035092032) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7453178241490100633620) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812127763) (lf 981877086803935272) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577771) (lf 7084369471799921393704) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1080983764853358682) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 8191264180520473935898) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590957989897477251082) (lf 100064618414134) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550840499) (lf 1080958476085690412) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 1103472079396962336) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 7453367415764194721854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 1008922871206674443) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 1080963973643829302) (lf 106115691405495) (lf 106115691405495)) (node (lf 8265136760400524181660) (lf 6124985642184786214924) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2751766537) (lf 8043591149838238384156) (lf 2751766537) (lf 2751766537)) (node (lf 98530627489893313900199942) (lf 1053947873035321408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 7674755343157132083220) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10537312403) (lf 837764098019508268) (lf 10537312403) (lf 10537312403)) (node (lf 3154468903) (lf 954855485617012776) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 1103492968507588616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 909815093041643552) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 918836587893719098) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098977826827436180) (lf 837768491569725492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 186922681647124) (lf 134704671260708) (lf 186922681647124) (lf 186922681647124)) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1008926172627337306) (lf 1351717) (lf 1351717)) (node (lf 4362592289) (lf 1035927976699265078) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 972862191302819852) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433739) (lf 837755301926486044) (lf 1433739) (lf 1433739)) (node (lf 32438613270563) (lf 8043618171436002656284) (lf 32438613270563) (lf 32438613270563)) (node (lf 4899528713) (lf 1080980466318344264) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 972870988067061782) (lf 1925227) (lf 1925227))) (node (node (lf 10256777031044682629126) (lf 1035922479140667403) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62126769446929) (lf 6715425585324827770924) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448519) (lf 909804098797781004) (lf 14027448519) (lf 14027448519)) (node (lf 1007707) (lf 7453277330577507614758) (lf 1007707) (lf 1007707))) (node (node (lf 121506572181645) (lf 105562444988480) (lf 121506572181645) (lf 121506572181645)) (node (lf 1107989974220161190) (lf 954862082686779444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610110881991) (lf 1103492972534120516) (lf 122610110881991) (lf 122610110881991)) (lf 3244321))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 810740302977712260) (lf 1080987065200279648) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13356277955) (lf 963872581550260282) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 8191120057635816423436) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288604689) (lf 1080949679992307723) (lf 3288604689) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 981870486714122268) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410282221763) (lf 128649974808648) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 7453223280784909303834) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805747849) (lf 981883684142137396) (lf 10805747849) (lf 10805747849)) (node (lf 106114751733905) (lf 837764095402262572) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573325) (lf 1103466581167652886) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 972885283060613162) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1080969472745799744) (lf 10805829787) (lf 10805829787)) (node (lf 33539064422427) (lf 981883681524891700) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 134705074339934) (lf 15101272277) (lf 15101272277)) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 963882479772155980) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362575901) (lf 864791190724673590) (lf 4362575901) (lf 4362575901)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 6641602571436743295004) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289283) (lf 8633995066380284166208) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 7010483405318030360596) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 92368037249064) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 7084387486198430908456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 1080990361923141732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16174940336) (lf 7453223284083444187168) (lf 16174940336) (lf 16174940336))) (node (node (lf 120407194837147) (lf 981884783653765174) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 1080958476085919788) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1103492970118201376) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 8191264200311683235902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3457347) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 1035944469373550603) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 954863183272247350) (lf 12953575607) (lf 12953575607)) (node (lf 53332690001999) (lf 666609718046916620) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 8633886960198017777692) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044291) (lf 981896874993221704) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040457) (lf 6051225692985136201750) (lf 6913040457) (lf 6913040457))) (node (node (lf 117110136283283) (lf 94567328710700) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 1035920280117641256) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1103503963624030216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 972870989006585892) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1008908577555300363) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691405335) (lf 8633913994989921583156) (lf 3691405335) (lf 3691405335)) (node (lf 119311307415701) (lf 1103492970520854566) (lf 119311307415701) (lf 119311307415701)) (lf 3195163))) (node (node (node (lf 73735) (lf 3342673) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 1053962166686400523) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779502624) (lf 864793387868880954) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8265145767599913156766) (lf 7453205258689818394636) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1433759) (lf 954848888546885643) (lf 1433759) (lf 1433759)) (node (lf 90068884532267570048622602) (lf 7527136358968959959068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416009) (lf 1053959967663112264) (lf 5436416009) (lf 5436416009)) (node (lf 13355992209000575352874) (lf 7453367393773962166294) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14429642899) (lf 819754097288069172) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 8043591158634331406380) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972615) (lf 1103503963892465676) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 972885282792177702) (lf 2007277) (lf 2007277))) (node (node (lf 990878240020267148) (lf 981890277923356683) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362526773) (lf 98962757976116) (lf 4362526773) (lf 4362526773)) (node (lf 135804250415255) (lf 1103503967650562116) (lf 135804250415255) (lf 135804250415255)) (lf 3195173))) (node (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 128652189450340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 1035930175722520634) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 7453340366678639755276) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10805715085) (lf 810740300963545128) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350187) (lf 1080949679992668188) (lf 33538393350187) (lf 33538393350187)) (node (lf 129206509461699) (lf 1080992560946430024) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 7231889373497756303386) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 87970997764232) (lf 98965375451188) (lf 87970997764232) (lf 87970997764232)) (node (lf 7084346957107568115856) (lf 7896071249239915102252) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123709085556881) (lf 1103492969447112726) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 972888581595545642) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 116557561364552) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 1035926877187637300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 7453115184498247565320) (lf 50033349713947) (lf 50033349713947)) (lf 3440941))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 9060515912) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 8855491096656953032756) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 7453178234893030866952) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 127005875314855) (lf 1053968765970890854) (lf 127005875314855) (lf 127005875314855)) (node (lf 8338874188302428700867) (lf 918839882200711232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 7674755338759085572108) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940553) (lf 864783496492089384) (lf 14026940553) (lf 14026940553)) (node (lf 33538124849165) (lf 7084360464600666636328) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226456714) (lf 981901273710936148) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666798638) (lf 7453277323980437848090) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118757994430600) (lf 1053941278180196404) (lf 118757994430600) (lf 118757994430600)) (node (lf 1466419) (lf 918828887084433452) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118928) (lf 1103472078994309146) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178761) (lf 7453367408067613327408) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 12953329821) (lf 1035940071326973963) (lf 12953329821) (lf 12953329821)) (node (lf 35738356244535) (lf 954863182198407222) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 7674737322161552801800) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 335911) (lf 6715425576528734748700) (lf 335911) (lf 335911)) (node (lf 954875284410613892) (lf 963875880085143616) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 7453250299084138692628) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 1035920282600914984) (lf 1220629) (lf 1220629)) (node (lf 1062946280693907620) (lf 864783492264230952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849485) (lf 1103464381204840456) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 7453340377673756033056) (lf 811059) (lf 811059))) (node (node (lf 6862900449933387776138) (lf 1035927976698888203) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074901) (lf 7896026217641687826484) (lf 4094074901) (lf 4094074901)) (node (lf 14430134467) (lf 1103473179177041956) (lf 14430134467) (lf 14430134467)) (node (lf 3178773) (lf 972888583340376132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 1008923973604081750) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 8855401025763917086774) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 7674521151578461880332) (lf 15101321435) (lf 15101321435))) (node (node (lf 81605370723245044590002182) (lf 100064886702087) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768366002340) (lf 7822239228152575868956) (lf 96768366002340) (lf 96768366002340)) (node (lf 1035945575865442438) (lf 1080976068271767624) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 925797) (lf 8191048005539336503318) (lf 925797) (lf 925797))) (node (node (lf 14295670933) (lf 963864887586111532) (lf 14295670933) (lf 14295670933)) (node (lf 11745452199) (lf 918826689671823400) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1103469879031496716) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 7453367401470543560740) (lf 2023655) (lf 2023655))) (node (node (lf 10478020867438799912972) (lf 1035930175722176523) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11437260579116744491030) (lf 8043645206227906461748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834291348) (lf 1103492970789290026) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375389))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 123154631262304) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624206496) (lf 1008908577555415098) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457250336) (lf 7453232280287582666764) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 1140957193) (lf 1140957193)) (node (lf 102815948431523) (lf 864776897073512476) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 1053962166686400584) (lf 58829979607107) (lf 58829979607107)) (node (lf 129758144512170) (lf 8191264178321450680342) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 7896026205551422750854) (lf 98965106786356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 819749695013699628) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192783) (lf 1103472078591655956) (lf 62128917192783) (lf 62128917192783)) (node (lf 2015454) (lf 909818391576526886) (lf 2015454) (lf 2015454))) (node (node (lf 4228128799) (lf 105562176782400) (lf 4228128799) (lf 4228128799)) (node (lf 532533) (lf 8265060178308352278580) (lf 532533) (lf 532533)) (node (lf 9076798002144061571222) (lf 134703462858822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 126453166161992) (lf 53328528777233) (lf 53328528777233)) (node (lf 102816283967642) (lf 8633913996089433210934) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 7453232278088559411208) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 8486322021408760414342) (lf 1080992562758418538) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128323) (lf 1008911876090298432) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 7453160227091591118868) (lf 6913024035) (lf 6913024035))) (node (node (lf 1204243) (lf 918826692289069096) (lf 1204243) (lf 1204243)) (node (lf 11068316686594672459788) (lf 8633886966795087544360) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388921925) (lf 1080981565830103126) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 7453376403172240179226) (lf 7584211025) (lf 7584211025))) (node (node (lf 32437673615379) (lf 837769595577647158) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840803) (lf 94564711465004) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 909811795379175450) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 972888581998198832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 1080976070084001868) (lf 123708011454621) (lf 123708011454621)) (node (lf 11732417495893935505438) (lf 100062269603894) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832804045) (lf 8191264170624869285896) (lf 14832804045) (lf 14832804045))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670245) (lf 7527082315773431414812) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 1008911876358930496) (lf 56630151028807) (lf 56630151028807)) (node (lf 135255434215622) (lf 972881983049285652) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 10182836931262867980292) (lf 819749693805658123) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288719403) (lf 8486367057400671240232) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 1103486371437723656) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7674755349754201849888) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 864793387331960843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99517816152213) (lf 8486322028001467220020) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1103490771363348516) (lf 1744981) (lf 1744981)) (node (lf 3293461) (lf 972891882009526342) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 1053959967663112203) (lf 15235080355) (lf 15235080355)) (node (lf 7084410014100092207262) (lf 1008906378800791606) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 7010456379322219577356) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433745) (lf 774704907143184412) (lf 1433745) (lf 1433745)) (node (lf 96768365985928) (lf 7084387479601361141788) (lf 96768365985928) (lf 96768365985928)) (node (lf 40136939708425) (lf 116554944118856) (lf 40136939708425) (lf 40136939708425)) (node (lf 925769) (lf 7453232285785140805654) (lf 925769) (lf 925769))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 1053934678895788072) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 8191264186018032074788) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 1080966174479351866) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802505322647) (lf 8633941016587685855284) (lf 135802505322647) (lf 135802505322647)) (node (lf 1540282755446358038) (lf 1103492972131467326) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3522845))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6641602578041397330052) (lf 1053965465221333003) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 1080966172667084858) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 7453250294686092181516) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 2214731785) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 918820090991411228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1053965465221333064) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177963) (lf 7453205266386399789082) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805764233) (lf 918833289358835764) (lf 10805764233) (lf 10805764233)) (node (lf 106114751766673) (lf 819749696892747820) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 1103496267847827476) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510599358) (lf 972874287944171562) (lf 16510599358) (lf 16510599358))) (node (node (lf 6375596059) (lf 1035933476740448320) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 963869283015376948) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 134703731294282) (lf 123709622509781) (lf 123709622509781)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225552) (lf 131948912115723) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4094124061) (lf 7822284278442500816950) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867210) (lf 7453277314084833198088) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 756690504137375772) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042054213) (lf 1080969471201968192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 972862191839690772) (lf 15772442819) (lf 15772442819))) (node (node (lf 5570256915) (lf 981877083783626763) (lf 5570256915) (lf 5570256915)) (node (lf 95119232770189) (lf 819747495990444072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 1035951066443448416) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175169744) (lf 909811794506760218) (lf 16175169744) (lf 16175169744))) (node (node (lf 85232590957988797898440714) (lf 100064886849590) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12148170915) (lf 918828888695078956) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 747685507328426016) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 7453376422963449479230) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 1008922874092453972) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405487) (lf 8265060179407863906358) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911))) (node (node (lf 139275) (lf 3391869) (lf 139275) (lf 139275)) (node (lf 3288670217) (lf 8264952078723155656732) (lf 3288670217) (lf 3288670217)) (node (lf 98531217785703672605851654) (lf 1080969471202197568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135255433986214) (lf 972888580119150612) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 12147925139) (lf 864785690750451723) (lf 12147925139) (lf 12147925139)) (node (lf 4228243499) (lf 963862685005971496) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 909801899774525448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 7453232293481722200100) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 954865381221548043) (lf 33537319477275) (lf 33537319477275)) (node (lf 134152566636692) (lf 7822257255745224917044) (lf 134152566636692) (lf 134152566636692)) (node (lf 1531270608053633044) (lf 1103503965503078436) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 119853479051275) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356162593) (lf 1053942375477182518) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 693631315811188748) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695883) (lf 864776899690758172) (lf 1695883) (lf 1695883)) (node (lf 58827831877675) (lf 837755299309240348) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416069) (lf 981902372551442504) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 7453277321781414592534) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256777044239291965446) (lf 1053936877918584843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 91880723694654925561987088) (lf 7084360466799689891884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966989007) (lf 1103496267310956556) (lf 14966989007) (lf 14966989007)) (node (lf 1007675) (lf 7453340380972290916390) (lf 1007675) (lf 1007675))) (node (node (lf 720662262378037388) (lf 918839886428602432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107989974220161174) (lf 963869282075738164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881943) (lf 1103496271069052996) (lf 122610110881943) (lf 122610110881943)) (lf 3277089))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 810742502000967812) (lf 126450683117579) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624713411) (lf 981886980059775034) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 765688909849247756) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436088337) (lf 1080949681804935196) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 1008892084880998428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 131948912345160) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177901) (lf 7453232287984164061210) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942549) (lf 1008905281637974068) (lf 14563942549) (lf 14563942549)) (node (lf 132504104607913) (lf 864785691287486508) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595533) (lf 1103469879702585366) (lf 132505178595533) (lf 132505178595533)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 1080969473014235200) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 8634058110177997701172) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 122060287205470) (lf 123159866687700) (lf 123159866687700)) (lf 3309867)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 12953329823) (lf 981896878281670732) (lf 12953329823) (lf 12953329823)) (node (lf 4094074925) (lf 8486367065097252634678) (lf 4094074925) (lf 4094074925)) (node (lf 999919527894007962) (lf 7453367386077380771848) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81000834017453136196747268) (lf 3342703) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288670247) (lf 7084324429206577840156) (lf 3288670247) (lf 3288670247)) (node (lf 116561924366530) (lf 954868680830386240) (lf 116561924366530) (lf 116561924366530)) (node (lf 1603336999258325028) (lf 7453205263087864905748) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403111059) (lf 92365687947275) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577765) (lf 837761894499958824) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 1080992560946430052) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506990543024) (lf 7453232291282698944544) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 120407060603027) (lf 1008906381149601846) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 7084369478396991160372) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 909815093914058784) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 909831585716060222) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 1035944471856726100) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 8634031089679745056822) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 5682272791614206427148) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 253963) (lf 3506557) (lf 253963) (lf 253963)) (node (lf 92919941079177) (lf 8855247889082935050268) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023109831) (lf 1008918473160097864) (lf 127008023109831) (lf 127008023109831)) (node (lf 925799) (lf 6125012669280108625942) (lf 925799) (lf 925799))) (node (node (lf 12147990677) (lf 918828887084204043) (lf 12147990677) (lf 12147990677)) (node (lf 7449600047) (lf 1053934678895558696) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 134699302109192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 8191120070829955956772) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 1008908580441292858) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228309031) (lf 864790089333997620) (lf 4228309031) (lf 4228309031)) (node (lf 9003002018649834406084) (lf 909818392448942118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244315))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 1053962168901124186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 918836583665827898) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 6272631652368769122316) (lf 1843297) (lf 1843297))) (node (node (lf 1695903) (lf 954848892238331932) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 7822284264148849655836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1080981565829988424) (lf 1663051) (lf 1663051)) (node (lf 13355992207350703931434) (lf 7674728322658879438870) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 12282224791) (lf 819754097556504628) (lf 12282224791) (lf 12282224791)) (node (lf 106114751783085) (lf 8264952087519248678956) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 134699570544652) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 7453376409769309945894) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489035404) (lf 981890281211904064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3691421737) (lf 1035926877187407924) (lf 3691421737) (lf 3691421737)) (node (lf 118211661586583) (lf 134703328641092) (lf 118211661586583) (lf 118211661586583)) (lf 3227941))) (node (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 131950455947364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1053944574500438074) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 972881982512414732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11879456909) (lf 810740301231980584) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 1035913683048103964) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 8855392030659290234956) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 7305676349792728727578) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972865490509791368) (lf 1035926879402246196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8855234388183685070992) (lf 8265006130714777223212) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 1103496267982045206) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 8191264189316566958122) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 119856096297032) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550600218) (lf 1053941275965554740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 7453151213295266594824) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457325))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 6711476235) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466155454634) (lf 7084387493895012302902) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610379350219) (lf 972862191034384392) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 1080990361923141643) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 954868679756546112) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 972888579582279692) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879587985) (lf 864783496760524840) (lf 11879587985) (lf 11879587985)) (node (lf 11068316686594672508964) (lf 810740296735686696) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8634058123378647646346) (lf 1035944469373681748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143398363182) (lf 7453340374375221149722) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 1080962875676033076) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 954857684640268332) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 765696607303057434) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211529) (lf 972885283463266352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3162431) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 1053954470104891403) (lf 15100813469) (lf 15100813469)) (node (lf 34638576148527) (lf 963870381587365942) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 972886380290555912) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 2751782921) (lf 6862999529118679597084) (lf 2751782921) (lf 2751782921)) (node (lf 116561924366468) (lf 8855401031261475225664) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029808136231) (lf 972870987932844052) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190509587) (lf 1053934681110429736) (lf 46731190509587) (lf 46731190509587)) (node (lf 1062946280693907596) (lf 7822284270745919422504) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 1103469878763061256) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 972881983854592032) (lf 679987) (lf 679987))) (node (node (lf 8043492070650799079562) (lf 1053942377691824182) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3557072917) (lf 8043600170231632674868) (lf 3557072917) (lf 3557072917)) (node (lf 14430134419) (lf 1103475378200330276) (lf 14430134419) (lf 14430134419)) (node (lf 3195157) (lf 972891881875308612) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 117654455762955) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 8265123229802647207990) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195679) (lf 5903651734897633214476) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187979) (lf 126452897726475) (lf 1187979) (lf 1187979)) (node (lf 792726454291169416) (lf 819740900799725596) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466157489704943750) (lf 963886874261880904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584129065) (lf 6272613643467817746454) (lf 7584129065) (lf 7584129065))) (node (node (lf 99516339626117) (lf 981879282806915083) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226795) (lf 954855486690852904) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 2023639) (lf 7453376408669798318116) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 1035930178205564986) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642841255) (lf 8265006135112823734324) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 909820591472197674) (lf 1761367) (lf 1761367)) (lf 3440925))) (node (node (node (lf 1368199) (lf 3539285) (lf 1368199) (lf 1368199)) (node (lf 95119098552453) (lf 1035951068658057312) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953452704) (lf 102261292859450) (lf 12953452704) (lf 12953452704)) (node (lf 193520556703776) (lf 6494019602851450667020) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 2214731789) (lf 1008892087766876188) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 8486367050803601473564) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 1080983764853276744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129758144315562) (lf 909809595483504662) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 10805764245) (lf 98960878764043) (lf 10805764245) (lf 10805764245)) (node (lf 106114751766697) (lf 7527091331768779194412) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395977) (lf 1103489670777962516) (lf 53331750395977) (lf 53331750395977)) (node (lf 2015422) (lf 972891879862042662) (lf 2015422) (lf 2015422))) (node (node (lf 6375612447) (lf 105559827677195) (lf 6375612447) (lf 6375612447)) (node (lf 434217) (lf 918833286741590068) (lf 434217) (lf 434217)) (node (lf 9076770979996205891734) (lf 1103496271471706186) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 128649974579211) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575931) (lf 8855274924974350483510) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066907) (lf 972868788104249352) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 24740957921293) (lf 3457387) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707362447494) (lf 6641584557038233780252) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55531042021443) (lf 105559827742784) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772475619) (lf 6272586620770541846548) (lf 15772475619) (lf 15772475619))) (node (node (lf 1543675923) (lf 954855489039663144) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 8855247895680004816936) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1035947767908565082) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 7674755346455666966554) (lf 7584210993) (lf 7584210993))) (node (node (lf 85231410240267290920763402) (lf 864791193073483830) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959840787) (lf 1035922479140896812) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 936833393143447578) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 8191264192615101841456) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3309887) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 981901273039798283) (lf 12953329809) (lf 12953329809)) (node (lf 11732417495893667069982) (lf 1035927976699035702) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832803997) (lf 909801898902110216) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751766537) (lf 7822230220953321111580) (lf 2751766537) (lf 2751766537)) (node (lf 56630151012419) (lf 8486511185782886891584) (lf 56630151012419) (lf 56630151012419)) (node (lf 135255434215590) (lf 7453367392674450538516) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10182981046450943836164) (lf 819749699509993516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3288719399) (lf 8633941009990616088616) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1103489669972656136) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 972888580924456992) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 864793392365174842) (lf 1286173) (lf 1286173)) (node (lf 134152566751396) (lf 8633895980591412068404) (lf 134152566751396) (lf 134152566751396)) (node (lf 46734814781461) (lf 1103492970386636836) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 972891882277961802) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1080981567642140758) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 8634085132875273601078) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 7305604284502109274124) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695889) (lf 810733704162213916) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 837755297430192156) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1035944469373550664) (lf 5436416071) (lf 5436416071)) (node (lf 925737) (lf 972868789043773462) (lf 925737) (lf 925737))) (node (node (lf 1237015) (lf 94564711235595) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 1080956277062664232) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 1103490769752735756) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7453250308979743342630) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 105562176553024) (lf 121506840682645) (lf 121506840682645)) (node (lf 135801968320663) (lf 8855301945472603127860) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540278906820018198) (lf 909831586588475454) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 810742502202319010) (lf 1053965467436007520) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6644342851) (lf 918836585276473402) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 7674611223571009454092) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 3288473609) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 954848888547246108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 1080987063388209224) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 972865490777276442) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563942551) (lf 954862086377865268) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607917) (lf 8633895976193365557292) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298487312) (lf 134704671129620) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 7453340383171314171946) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1053947873035026443) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 8634040095779488186420) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 134704671621200) (lf 14564384981) (lf 14564384981)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 131950724382792) (lf 10805829789) (lf 10805829789)) (node (lf 4362575925) (lf 8043645207327418089526) (lf 4362575925) (lf 4362575925)) (node (lf 999920078253867162) (lf 7453340364479616499720) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 756690506016423964) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 7822338327135587500096) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 693635713857699860) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 981877087072370728) (lf 10134659219) (lf 10134659219)) (node (lf 130303739125925) (lf 819747497869492264) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061920104460) (lf 1080987063388242016) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175169712) (lf 118757591466010) (lf 16175169712) (lf 16175169712))) (node (node (lf 85232590957989897410068490) (lf 918834388870463542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148170899) (lf 954857685714108460) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 1103489671583268896) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 7674755366246876266558) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 116554944118795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405471) (lf 918834386253217846) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 3288670217) (lf 810733701544968220) (lf 3288670217) (lf 3288670217)) (node (lf 118211393151171) (lf 954875276826345544) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108012517094375590) (lf 8191264177221939052564) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295408787) (lf 864785695783780396) (lf 14295408787) (lf 14295408787)) (node (lf 7449468971) (lf 981877083783888936) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 1103496267042521096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 7453250307880231714852) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 981886979388424203) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 186922681532436) (lf 134701181157412) (lf 186922681532436) (lf 186922681532436)) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 119856096378970) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 1080963973644058678) (lf 35738221944865) (lf 35738221944865)) (node (lf 14967038159) (lf 6272613637970259607564) (lf 14967038159) (lf 14967038159))) (node (node (lf 1433735) (lf 85771235688476) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 8633913981795782049820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 117654455763016) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549514) (lf 7453340372176197894166) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10671546515) (lf 1053936880133685292) (lf 10671546515) (lf 10671546515)) (node (lf 91882494582086001678942224) (lf 810742495758942252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 134704671064076) (lf 13893198023) (lf 13893198023)) (node (lf 1007677) (lf 972881984257245222) (lf 1007677) (lf 1007677))) (node (node (lf 990879889489084564) (lf 954868683447631936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1107986125593821334) (lf 981883680853655604) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804250415303) (lf 134704671522884) (lf 135804250415303) (lf 135804250415303)) (lf 3293473))) (node (node (node (lf 11342585993) (lf 3539291) (lf 11342585993) (lf 11342585993)) (node (lf 810742502202318980) (lf 126453166162020) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161584323) (lf 8634058113476532584506) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 7453277316283856453644) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436219409) (lf 774711497837576203) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 85768618442780) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1053968763756265544) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 972868789312208922) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563844233) (lf 1008905281906409524) (lf 14563844233) (lf 14563844233)) (node (lf 132503030800529) (lf 7527136367765052981292) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353743) (lf 1103472078725873686) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 7674737340853250474026) (lf 3227907) (lf 3227907))) (node (node (lf 12819112095) (lf 112159514787912) (lf 12819112095) (lf 12819112095)) (node (lf 32439015923739) (lf 1008905279289163828) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 14496522350) (lf 1794139) (lf 1794139)) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 15100813471) (lf 1008918476045942860) (lf 15100813471) (lf 15100813471)) (node (lf 4094074909) (lf 8633941017687197483062) (lf 4094074909) (lf 4094074909)) (node (lf 15101305051) (lf 7674728314962298044424) (lf 15101305051) (lf 15101305051))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663433) (lf 774704902646890524) (lf 26940786663433) (lf 26940786663433)) (node (lf 954875284410613892) (lf 8486457142587358347328) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 720657311621971988) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 92368305684520) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577741) (lf 837761896379007016) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 16443441275) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007699) (lf 7453250305681208459296) (lf 1007699) (lf 1007699))) (node (node (lf 120409073885339) (lf 1008906381418037302) (lf 120409073885339) (lf 120409073885339)) (node (lf 6863008549520194945170) (lf 819754093060210740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 1103496268653133856) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 1053958868151468043) (lf 2886000675) (lf 2886000675)) (node (lf 12953575583) (lf 8855392018564662329398) (lf 12953575583) (lf 12953575583)) (node (lf 52232909938767) (lf 6272568601973985820684) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 97318121824393) (lf 6863008536317934354460) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583311200390) (lf 112156897542216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584145481) (lf 6272586621870053474326) (lf 7584145481) (lf 7584145481))) (node (node (lf 14295474325) (lf 918828891312324652) (lf 14295474325) (lf 14295474325)) (node (lf 11879702699) (lf 1080956277062434856) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7453277329477995986980) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478020867438799962132) (lf 102263641899066) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228309015) (lf 7527136372163099492404) (lf 4228309015) (lf 4228309015)) (node (lf 9003002018649834406036) (lf 118758396878886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277083))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 88255274414891845003001860) (lf 1080983766665396314) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624206496) (lf 954865381221662778) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332689952801) (lf 7453223273088327909388) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695919) (lf 963856091493089308) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 7896071240443822080028) (lf 96218878664867) (lf 96218878664867)) (node (lf 50032947060803) (lf 1008926169741606984) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 7453376400973216923670) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14429708439) (lf 837768496066019380) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 810742497637990444) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 1103464382010146836) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941725) (lf 7674755353052736733222) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1008911878707740736) (lf 1302559) (lf 1302559)) (node (lf 450613) (lf 1053941275965325364) (lf 450613) (lf 450613)) (node (lf 122609976533143) (lf 1103496271203270726) (lf 122609976533143) (lf 122609976533143)) (lf 3309861))) (node (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 131948912345099) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15235342531) (lf 1080966172667314234) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 7453367388276404027404) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14026940557) (lf 819747500218302504) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 1080949679992897564) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1035940071327170636) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 7453250302382673575962) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118757994446996) (lf 1035926877187244043) (lf 118757994446996) (lf 118757994446996)) (node (lf 8855301943827497320592) (lf 864785693166534700) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 134704671146006) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 909820590599782442) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 123151745351691) (lf 14966579355) (lf 14966579355)) (node (lf 94905178115550791936065562) (lf 1080962874132430900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002650) (lf 7453160220494521352200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506477))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 9328951368) (lf 1318945) (lf 1318945)) (node (lf 104466155454618) (lf 837769591081353270) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610379350171) (lf 7453205256490795139080) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 6715398561535624495238) (lf 1080990363735162982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734143692867) (lf 963875879145504832) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 909804097925365772) (lf 7181492323) (lf 7181492323))) (node (node (lf 14027071633) (lf 92368037019688) (lf 14027071633) (lf 14027071633)) (node (lf 11068316686594672508940) (lf 8264952085320225423400) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8634058124478159274122) (lf 1080980466318475348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 972881983451938842) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 1080962874132037643) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 963864884029227052) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670224) (lf 1103489671180615706) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 7453376415266868084784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3211583) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 1053954472319729740) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638576148511) (lf 981884780365283382) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 7674755336560062316552) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670245) (lf 7084360458003596869660) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 981890278594658368) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7453277320681902964756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46731190509573) (lf 1080956278874701864) (lf 46731190509573) (lf 46731190509573)) (node (lf 1062944631225090188) (lf 8265006128515753967656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1103472077786349576) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666398938913718322) (lf 7453367399271520305184) (lf 1666398938913718322) (lf 1666398938913718322))) (node (node (lf 8043618172539944263818) (lf 1080963975187660854) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33538661720085) (lf 8264961099116549947444) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 1103486373316771876) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7674755370644922777670) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 117657073123414) (lf 11476983971) (lf 11476983971)) (node (lf 12819292335) (lf 981884781036519478) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 6125012663782550487052) (lf 15101321431) (lf 15101321431))) (node (node (lf 1187975) (lf 756690508633669660) (lf 1187975) (lf 1187975)) (node (lf 92919873962120) (lf 8633895967397272535068) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535120453701) (lf 981901273039798344) (lf 44535120453701) (lf 44535120453701)) (node (lf 827465) (lf 7453205264187376533526) (lf 827465) (lf 827465))) (node (node (lf 117110136348821) (lf 981879286095626284) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 963862685945610280) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1103473177566429196) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 7674755351953225105444) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397517) (lf 1053944574500093963) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642841239) (lf 864790091213045812) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1103492971191943216) (lf 52232641372183) (lf 52232641372183)) (lf 3473693))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 99517145063557) (lf 1035951066443415563) (lf 99517145063557) (lf 99517145063557)) (node (lf 1597507) (lf 1035930175722291258) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7231889365801174908940) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 3288473613) (lf 85768618082315) (lf 3288473613) (lf 3288473613)) (node (lf 129205167055019) (lf 8633941003393546321948) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 123152013983816) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1062978719843958954) (lf 6272613645666841002010) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10134659209) (lf 98965375221812) (lf 10134659209) (lf 10134659209)) (node (lf 97318390276241) (lf 7822239236948668891180) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843418185) (lf 1103492969312894996) (lf 62127843418185) (lf 62127843418185)) (node (lf 16510599358) (lf 7231916403891613597738) (lf 16510599358) (lf 16510599358))) (node (node (lf 2080595991) (lf 105562445217856) (lf 2080595991) (lf 2080595991)) (node (lf 532521) (lf 954862083760619572) (lf 532521) (lf 532521)) (node (lf 9076798002144061472918) (lf 118760812798026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 128652189450312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094124085) (lf 864791188845625398) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 7453250292487068925960) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 24740957888517) (lf 3506539) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 6715371533333206204444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1035933474257174592) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812111379) (lf 954855489308098600) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 6863008542915004121128) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1053962166686482522) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 972888580521803802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 864791193341919286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282405043) (lf 1053936877918814252) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 118757591572506) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 909823889134665776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 981901276328181844) (lf 15100813457) (lf 15100813457)) (node (lf 11732412989545260630046) (lf 1053942375476953142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 972891877848776712) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 335909) (lf 7896017197248293535772) (lf 335909) (lf 335909)) (node (lf 56630687948871) (lf 1035933474257403968) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008761233574) (lf 7453376399873705295892) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 10182981059645083369476) (lf 837764092583575563) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228259887) (lf 918826688061177896) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 1103490769484300296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 8191264183819008819232) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 102263910105146) (lf 18143888236565) (lf 18143888236565)) (node (lf 134152566751380) (lf 8855256909476329340980) (lf 134152566751380) (lf 134152566751380)) (node (lf 186922681647172) (lf 1103496268921569316) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211543) (lf 999917878088810570) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1008926169741606923) (lf 15235113123) (lf 15235113123)) (node (lf 4362592305) (lf 8855446061760190873654) (lf 4362592305) (lf 4362592305)) (node (lf 14967070935) (lf 7453178237092054122508) (lf 14967070935) (lf 14967070935))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 32438747504683) (lf 7822257242551085383708) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 1053958868151468104) (lf 44535120453641) (lf 44535120453641)) (node (lf 598057) (lf 7453250300183650320406) (lf 598057) (lf 598057))) (node (node (lf 10256632915856606773254) (lf 94567328940076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62125695672337) (lf 8855473075661373751336) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448523) (lf 1103492968776024076) (lf 14027448523) (lf 14027448523)) (node (lf 1007723) (lf 972870989140803622) (lf 1007723) (lf 1007723))) (node (node (lf 121506840682637) (lf 105557948629003) (lf 121506840682637) (lf 121506840682637)) (node (lf 855784546461073558) (lf 918833285130944564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 1103490773510832196) (lf 119311441748167) (lf 119311441748167)) (lf 3211553))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 774711505958748292) (lf 1080987064931844192) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97322144410151951708749891) (lf 8634031091878768312378) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961617) (lf 972870987395973132) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5435957257) (lf 1053928084040663068) (lf 5435957257) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 963856087936204828) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206509478091) (lf 126450683117640) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 6272631660065350516762) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563860617) (lf 963869285632622644) (lf 14563860617) (lf 14563860617)) (node (lf 132503030833297) (lf 837764093523214380) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 118757188919316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1053947875249963072) (lf 6375596055) (lf 6375596055)) (node (lf 33539064487963) (lf 8265123228703135580212) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272279) (lf 118761215451216) (lf 15101272279) (lf 15101272279)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 954875280517398604) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 999920078253801626) (lf 972881982243979272) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 8633832917002489233436) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 918839883811356736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806341) (lf 6272613642368306118676) (lf 6778806341) (lf 6778806341))) (node (node (lf 10403094675) (lf 1008898684568207400) (lf 10403094675) (lf 10403094675)) (node (lf 130303739125901) (lf 8633895973994342301736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 1053968763756265572) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506990543024) (lf 6272631663363885400096) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 102815008792731) (lf 954863185889493046) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 1035922479141126188) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 891800695404544032) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 972888582937722942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 116557561495636) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 8633995060882726027318) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034767) (lf 7453151215494289850380) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (node (lf 335881) (lf 8486313007608072929308) (lf 335881) (lf 335881)) (node (lf 127007486173379) (lf 963882476215304264) (lf 127007486173379) (lf 127007486173379)) (node (lf 843877) (lf 909808495971876884) (lf 843877) (lf 843877))) (node (node (lf 99516339626131) (lf 94562832187403) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 92365688209448) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 134704671031304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7674611236765148987428) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 981886982677020730) (lf 33537051025429) (lf 33537051025429)) (node (lf 3691405351) (lf 837768493448773684) (lf 3691405351) (lf 3691405351)) (node (lf 121510599237829) (lf 1103490771497566246) (lf 121510599237829) (lf 121510599237829)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1035947767908483083) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 8855473083357955145782) (lf 4362477601) (lf 4362477601)) (node (lf 14967038111) (lf 7010483400919983849484) (lf 14967038111) (lf 14967038111))) (node (node (lf 1695879) (lf 918820095219302428) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 864776895194464284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 1035945568885194824) (lf 4899512329) (lf 4899512329)) (node (lf 13355992209000575549482) (lf 972881983183503382) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 12282159251) (lf 1080958476085461003) (lf 12282159251) (lf 12282159251)) (node (lf 91882494649641645491159056) (lf 7527082324569524437036) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 118756652048396) (lf 14966972619) (lf 14966972619)) (node (lf 25502367804) (lf 7453367402570055188518) (lf 25502367804) (lf 25502367804))) (node (node (lf 990879889489084556) (lf 963875882702389312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1107989974220062870) (lf 1008905279020531764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 118760410144836) (lf 119311441649815) (lf 119311441649815)) (lf 3178789))) (node (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368103) (lf 128649974808587) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1008908577824047162) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 972874285930905612) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731940489) (lf 774711504212951080) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 1035913683047874588) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 1080990361923141704) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080994218401956012) (lf 6494019610548032061466) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14563942537) (lf 98962757812235) (lf 14563942537) (lf 14563942537)) (node (lf 132504104607889) (lf 7822284272944942678060) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 1103489670912180246) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 7674755355251759988778) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 116553870278667) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665770) (lf 8634085131775761973300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 112156897542155) (lf 123708011454623) (lf 123708011454623)) (node (lf 4094009373) (lf 8855301946572114755638) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 972885280778911752) (lf 14832853205) (lf 14832853205))) (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670247) (lf 774704904525938716) (lf 3288670247) (lf 3288670247)) (node (lf 112163408068740) (lf 8634031095177303195712) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449927751) (lf 7453223277486374420500) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161240211) (lf 1035920282332479528) (lf 14161240211) (lf 14161240211)) (node (lf 130303739076749) (lf 8633913988392851816488) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1103458883646619656) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 7453277327278972731424) (lf 1007667) (lf 1007667))) (node (node (lf 120409073901723) (lf 100064618643510) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 134704671227936) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 972886384317087812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 1080980468130512980) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 8265105215404137693238) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 7231799293808627335180) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 97318121808009) (lf 7084369465202851627036) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177349128326) (lf 1035940071326974024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 843849) (lf 7453178242589612261398) (lf 843849) (lf 843849))) (node (node (lf 12147925125) (lf 954857684640038923) (lf 12147925125) (lf 12147925125)) (node (lf 11879702695) (lf 7822338313941447966760) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 1103466580496564236) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 972874287541518372) (lf 2007253) (lf 2007253))) (node (node (lf 10478020867438799962124) (lf 102261292744715) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 3691307031) (lf 7822284277342989189172) (lf 3691307031) (lf 3691307031)) (node (lf 9002984002601856041108) (lf 134701315375142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293467))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 123154362826848) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953567408) (lf 963872580610621498) (lf 12953567408) (lf 12953567408)) (node (lf 193520556818512) (lf 972867688861040652) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7600842271574581133446) (lf 981870486713761803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816082665643) (lf 8043645193033766928412) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 119853479051336) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7674755344256643710998) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14429905047) (lf 864790093561856052) (lf 14429905047) (lf 14429905047)) (node (lf 106114751783081) (lf 8633886968994110799916) (lf 106114751783081) (lf 106114751783081)) (node (lf 62127843434573) (lf 1103466581033435156) (lf 62127843434573) (lf 62127843434573)) (node (lf 16376496348) (lf 972888581327110182) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214846491) (lf 1008911876090232843) (lf 2214846491) (lf 2214846491)) (node (lf 532535) (lf 1080962874132201524) (lf 532535) (lf 532535)) (node (lf 9076798002144061571270) (lf 134704671539270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162407))) (node (node (node (lf 352267) (lf 3473761) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 131950724382820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 972885281047347212) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10805715081) (lf 819747500486737960) (lf 10805715081) (lf 10805715081)) (node (lf 33538124898317) (lf 774711501595705384) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043708269824413548682) (lf 1080976068271964236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143666995246) (lf 7674611231267590848538) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118757323341960) (lf 1035926879670681652) (lf 118757323341960) (lf 118757323341960)) (node (lf 8855301943827497287824) (lf 8633941012189639344172) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1080987069898670284) (lf 118757323137046) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3416479) (lf 7453340386469849055280) (lf 3416479) (lf 3416479))) (node (node (lf 12819095703) (lf 123154631229512) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124557991190806554) (lf 8634112153373526245428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844702937114) (lf 972859992011096072) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p33762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc4165131866e01740f490e92252411a892c29b224944be7a98f7f1c2a3b5419680ed053a44b60f39055877e4152895c44f1ed144a63f188a91051449e22791258542384a891c44f08a23c7a890c3bb077a3b2a88fc1ed20a921264178848a23b22b43db511b821a053a88cc08503fa442a03bc06100ed445e08b802e9fbf01247ef511583e6037a889c02d0945444611f826ea13f427c16d510f81ea150c061479f8f3e030a86cc05d21b14436084855101bd442e08491098aa6037a883c29100ed1ea644b87a8907f418441f407380b201ca882c331208d211e41f88af108d440e043833d01bd140e0448502a2030dbc06f45078112141a87fc065067e037a003c059000d43f61dd9046a1f7001403550f985b600340c650f78066026287ac059099e12ca85ac059006e08ec85a82da800f001c03650f380b20542878c451085543be1fa8fc298eb1e6406145f787e61b4c2fb8c74a093412413d50ed81da4152875c059052e00dc03550e987e610a2873c47109794396075829d065a4152871c0590072135c03650e188a60d5a86fc65d0add43760ee80c901b21c142168709089a0dfa82ac05920fe21dc3f38279001a001482a507f80b21e2c3da907ea0eb41d4823482b912e20aa86dc44d05ea0de286cc11103ce01fc1f983c1031a432c86bd0770f75417600780c320ba1dc286ac8770fe5417e043905ea1a707a403e90d2908b20bc42250d38852063441688770f7d1e6e3cd80c2a12b425410750cf80b2038c86750d181920de2867c09500da43368498792a19704440a750c98b2618d42fe48b580ca22d2863cd0d09be33f216ac07f05a9431683b87d0a187225c3f850c185ae42fe04a90bd8fe621dc3cb50bb81f60c641bc50b9810603ec18c908aa16f081c23050b58fe6003c43b877aa16717a40b685dea1631084230503f82ca118245ac33f207d21b645a886ca15f41dc3f747a18f42030a42ec8b510b93fee3f58ffb06a542b61158462a15715dc38b50a981f241c2853c38710370fe43c0c781103542961d28258a14703dc3be50438192033c82150a185ae427e061905d0fd9427645687eaa137080c06f5099889a0d5a84bc8a90fc542563e8909391521e1a832c05d053a4192848c8bf10350d563f6907b06a9423e45787909f871c9c3ab8fc3113d22de45b8756a11b03f4845c04f0151422603f805d047a420416b87e1210f22bc3f6508584561192839c05d21011df6041804501511dbe3ef87e70ede1df43c1884320e51e763ce80c2a0e741cc037484191522102841c7df210308f413d5075a0ea1f92822c05b0066038c822507f80d6000c0a7507d812a0d4c3c8907b915e200a83cc0890a9e037a83bc8a90f6141d67fc814e90131df44045073800e12ca838c0830396410a837c8ad0f591dce02d8772a0db016c01b80eb208b01ac06190450f0541ae44b87bca0d3088c2325051a0a21f7a833c1e7029d419601a806aa0c722b43ef5061915e1ee282fc24105e520f6456883ca0bb22bc3cd505b80fe0cac22b80f10eed416602e829b08ae09e410787df115a1f323bbc20f018641143e641a7810a069a3b9c11101861e643cd879d0ede1dcc3bb87cd0f721ec4108818f0c6a054282bc7b3112e1f9282ac14f00d6414e3d69051915a1e0a827c8af0f4909d604382749fd702247f5504d80b6053a825c77d0fcd41263f380c30efa1e8213ac34505dd09b6136801704e906ae04281aaa08f08f413c41ab823606aa822c8ad0f31410e02680a8a08301941a3903f847e0a1a7eac04b1fa940f62ad8530a07702140d5424b84621192124c24904961cf2804c62f201140e639f875ea05b0dcc816503782be0f5281ac0a10a7540ce0c481bca06304ec815c741205540be0838234a05b081c23247818f0222c64588756916722cc32f502b871e0eba814c661116721ec3bfc77f11661d5a813cfef005d4096330858d10fa408e42f85b0a043197c42e88b510f5407e39f85990bda18b409e85bca03b1cfc1c88143075d22864508726a03715ec38b50198f8a217e455885ea02f041c232501590e6220c410501390b621ae45f886aa0231724807c85b10cf22fc433480b9156202a806c37706c6037a805c62f014208a40eb5009844e02840eb5007868a0baa2c4c34305d915fe2bf80cd0b1140162c685ae8487090c120840a9fcf15647f35003886e101a2f3c4790bcd3f9e2e88fe6a00302242aa84790a0d0eb63a083ac9fff38bc2668e249ffb0d543ef8ffb915a2002100c5590402177432c4ff9912e1eca7fbc39107593fd63a28fe69fe7034c06b802e9fe31d5c44288ab116d3fbe12182450e793fb6033855509793fae2ab85069fd3189c29b4fe783ee19627f2c6270a753f8e37a875e9fc319b42a985869fbf018408082bf00ed3f760998261005d179e044855509fd17862f387330bc119ce339875e9fb7199c3af4fd98aa23f5e0338471097d3f56030810300ed3f4e0308551097d3f462a884bc9f9f1bd47e6c72d1f9718bc3af4fc98ea2137c7e3c5fb1f8b1d5c4358fc3917e22c27e0c24705d53efe3a883051f7b1d5c3fd889d11713eee313875e9f731d4426f86009703047c0d24ae98832107c5c04aa195d2105c5504fb78b3a167c01744238ea60e24211840d07ed3ed61238343051d3ece3a886350b2617ea7d8c34d0609) (ReplayFast.packedGroup 6 0x1edc3ef800f104a063c84086890b2a43ba3bec0831efe1e1c79180f11e0a077c7b6823d00fa0cb407b804502ce3aa422b81af041e1f4c44b87f105ae0bd43be80ad0f2318bc0ea47879eda08f4782807d1efe0cb40b28ea90f0e39e407382fb007606d486047879e0a0594754810f1eda08f403e8f7f065a01746e6808301f205ac70a80ed053a00d483287830f0a22b4457876d0fbe1fac3d2800f2102411c16b8689076e0bd417b82f91e82013c05481ad0d7b04b4215c5911f85030e3d686bd085644dc19780c30f0e3bcc7018e4f1dfa3bac14e807b05f608f416b885521851e1e0f4878700ba1e447078e6b1e3a03b414e803308a606c43ccd09500d51e4603e832f07e608f416d8791053a439a3c8c32f1c0e43f46fc478780fa0cbc7a68e0b1e36398c1f980ed036200cc17d87b0818743e477e8e6b02ca3a8c0da8f4d1c1e0a74076805d03d201f401a832f20ca1e0c3c28787115a22bc45487990f2220140618097226644ac1ab51338a1214f4384855f22663dda87cc165065e01fc87c8e911de6380c727823d05f60b5c3f788a90f0e432a87cc07f02ca0cbc0f483f3227208f416d87ef115243e289dcdfb036a37e289cc07f1cc63a8417d810f036a0b643de818c88571af421591379e063d443f1cf6900fa0fcc19b823d0fc5209603e810f035e0632215c6bd0f5a10ac77e8f4d1c1e07a44128f1d08a6441c898cea3225f05a47bc51278d2600ba88fc5270b05441e07681af212a4192412cf4d01da07a4197816522563a8c1dd90650ff71e0c456882508591fb6376875e8f7f22743fd442b8d7a1eb43df842b0fda380c775908d1d2243860b48f0e8fdb08f403f832f07e61f8e16d87ef11521f8a215ce0b1de63c6c159832f01da07a41f9845300b201fc3f682db000a01ac3c188ad104a10aa3f6c453065e1fb44579106a11b114c0f1829d01da08f402e807f065e020c83287830f0e22b445487990fd61f4440280c305ae084c10790e105ea0bdc2b181ad1de242347865107904e10aa874c1af20e91efe03f832f0d7a1eb43df823d02ca43e445487ef05b60fcc7018e912196414487450f9865e1f8e3f190e980ba0eec8929046a19703b483248038a5619ca3dfc0f900fe0cbc35e87ad1c163bcc02c80ed03d20fcc0b28ea1056600d4087806b0f0622b43db87eb031a06b43d946bd8f5a1af47818f511ed20cdc03e823d07e60b6c3f688af104e07a40b583bb224643a235ec7ad0f7e200c0b586bc900f059c0e946bd9e3a114c0788efd03d20174197845d07760a6c0b38ea3181e06bc10787d10fa622a444b87e3100e09f435e835690070cbc03f823d02d643e48658e4f1dd60bec16b87ed115e200c14d90c2a1fb039c17d81b10fe543ee87d81b1035e38da87dce59036a3a6a3f9c07f07e60b6c3f988770f2e41ec0018094a1870cbc86150f9847a017419790cb1dd6078c0788453077643ea876c7e311521f9a865c23d00fe017419783f305b61fbc45487e30776432a873c7ef11521f8c02e832f21f9430e078845306a542fe1dd9130a0f701fc0f483f3218606323dfc32f1e9a3bcc03f81e907e605ac78d80f120e2398c17d81b105b21fcc43b87970f7e441a838c45301e20fcc0f4832f01ee41c417a877d035a41d610787b980fe1f4c3e78897115e1fc43dc90f8a0e30cbc1f980f108a607a403f82d90fda22bc3e78167041e06bc7504855a0f61fb23d8d0bf05b11eb642a87ad1ea63dfc7b68ed51e0a04440f3832d00ba0efc14d90748f5b1eb47818f511ed23b4c03e83f3066e08f416d87ef11521ec484147ad8f5a43b48388efd1d9e39ac073911f1e3a114c0d890c583d2420c862820ea0e30cbc03f823d20e2439c75f5107812a000c0c65071847a01fc02e832f0782441c1e0823d00fe017419783f320e20b6a883ce4f05f60b5c838d0710fdd43b61978f4d1de63b2c731807f03d20fcc08882fb05b21fcc43b87bf031a06c40da8f1b100305c475047ada0fe43b477e8ecf03d2011407b832f00c2420c3d688ad0f9a200488f8f1d01e2114c10781ad0efa0bd48838352a23f05dc7bc510f8d760d5a876c32f21da3afc0f683c1029e443c0788eeaa21f0f040f6823d00ba0cbc0a78eeb08a643ee3f3907191521f8c86547e780fe03dc3e887ef041e0b5c0d682f50ef9053e11e807f00ba03dc14d90470fce1f8c43b88a90f6a1fbc0a782d7021a0bd48388e90a1db08f403f832f21cf0fcc16d87ef11521f8c02e832f2242432e14d9046a10707a402e83c1219541fe7798ecb00b607a47a683f301ee0cbc84181ad0f6641fc3f750839d96044402d81e907e601fc0c687bb20ff22a43d891212195215683f912f1e09131602e8855098a1e0c34e88ad2105422e016827290ab01ac01c90e71f2115b688785430cba1e6445687cd10aa084c1a6856ca0ff43b47a88f4d1c163bcc765912106951ece03f808305b60b6411d82f521163cca1a5c1e901da01641f9807f065e432c3d687b30f6222b444b88a90f0641fc3f8882905b20d2c874507f80b201fc83f88770fe643ec16d50eda2420cdc8768e031e063afc076829d223d43b619b805d00fa07a487683f3047a0b6c3f787ed115222bc3f18827208e449c87450eda1da3da289ac067098943b619b81e91d9e383c14e90eca1870b6c3ded0c30f7944ce0838582905b)) (q (ReplayFast.packedGroup 6 0x8d231ec03501da01ac3c2904f021e04ac1d1812d0f06447483780591b760cac03f81e702a2220c0c7858d0c7a3f1a833c0ed065600dc17b823b20cb0b5c3f79059a12601aa823c7450c8e1d8a803c32b05ee3dfe02083ce8fc714a43af43cf84760e9416b82d984b21f6c3f740c381860ed416c83cf1efe3c0c7b4833307e607a411e82db0fe220ac21743d7836a20521e7c3cf05b2030c3f183d71dfa3db47358f1d03d2114c0d8834b05363f7470780330f313f760b78f788fc70b6414d80c305b20f5c77e83cf069605ac3f148a7820e16023f1cf6d1cd6383c89583b50fc520a628987fb90a222923f1c03301ce0cb40f487fb00d50f5e16c832d079e030c1da823d07ae393c17d87e305ad0f5e11e832d07ae1f8e3f79097053609e23d8d0971fd90f5e16d82d707e60bec73c43cf85b20f3c1eb8f7f0fc63c0a1ebc3cf05b2030c1da83d71dfa3db470787b11e3a114c45388039fee44c476747b19eda07a419683b5069605948958ea30ff6432a214c5871006160a1ebc2d9079e030c1da83d7085238546e68f051e46229c22a87ad8f623b52214c23d065a0ed4214829d1c0e380c22983f31ff60b6c8438826885308f419683b51fda1f8484382db07e6380c775908d114e3a448708ebe87af08f419683b507ae385414e8fed0fc2412c843878b05ae0bd485490cb1d510f5e1da9125047a0cb47f687e12096421c3c582db05ae0fcc17a8e032152432c74843cf85b2030c1da83cf07ae3dfc7818f6906660fcc0f4823d05b61fc4415912308510f5e1e782d901860ed43d683d71e3a3db414d80f11dfa077c229832d02ce3a8c0d7820f0fa21f5484b8809221e09f21ebc32d047a0f5c7828eeb08a6078c078829b21da3fb21ebc29b07ad205608788ba87af08f41968fed0fc2421c16d82d707e60bd479190a303be06b47ee43cf818605ac1a5c3cf0e6a0f5a16cc0c3076a3bcc7a98f4d1ea20fcc199834b1cc60bec16c87f11056113c7fd434b9de63d4c0f48f4d06660fcc7a880c3076a020c8238e0b01da0d2c765806320b23c6c2298429200e20a44138ea1102a421c026811505b60b6411b823b05ea00bc7998fb1073e0acc1f450599de60d2c76580ed03d20ccc1f981651d42113c1598035085201ac8498828a0931fc44158428a08f3bcc7a98f4d1ea241fc838816b1e3515b607a856ca08b153486e500783be43a27eec0f120b11dce0f587728f4b0cac3d247f386661fca7d8c019211531d603d907c95d30174824476f80fe42d202fc05f0edd2a860f0906c917f01ec82248bd827e3f7245dc33320f522e62a190de915f01ec86748ad83c2446a455c067221922a60f090f2914f078487248a18a8243d244ec07b21ed226e198908880df0164037406b80b201aa038c05900e101b602c806c8db31d3c36c46db8e9e1b6a36bc74f0dad1b563a786d48c071d4430145ff8ea217fa2fdc7510bf5063603e818c84f3017413c409980f6026204dc07b01350b5e03f82d6831f01f40c7419580fa0652259c05f0965025603d809489cb020427244b180be12c20c8c07d032109fe02e827e84f7017413d427d80ba09f20a8c05b02a1054e02d815289cf0204273409780f6025a16dc07f05b513a604084e887ef1d4c1fb46018ea218022fec7510bf90ffe3a983fe87fb1d4c1fe43fb8ea60fea1fcc75307f10b6603f82d8832701f40c9489995d22a8244bc4171f61224e45588a090d322ac43448139156204a442c8ab11091dd64548774902b22a440a47db91521f6a3d3c8a90f4d220e4568c748edb22b43b64837915a224a41ac8371069208e41b8822901f20dc40747ff906e1ffa3e5c8370f952206441888090e7220c43948639106218a428c88310a11f2644187c888df2274237488d913a2232427c89d109d221e44e88868ef722fc3bd4889917e2222417c82f11352166417885890ef21dc44c481990ee20623eec8770fb9205e44b88168fa7225c3e94771915e1dc23ecc8af0fb11d5e45e8756914b22ec3ab48a391721d5a393c8a70e4d227e45287269073228c393477b913e1c9a237c83908dd003e3bd800e8ef31de400747758eea003a3b8c771001d1db63b6800e8f3303ac02c87989ff70fcc0f4833308513fde02c81df01da0a7401a81af0f313fb602e91049fcf044402d9066904b077c4124fe18ea243222c4c0870b113f4604390068cd719ac7f34fc180ce3f427dac1071fc113fe04484fe8163020c05840ad810602b21d8c74107610a1e03282868a030224280450581121412147c065051d0a2e032828a85130194144428d80ca0a32179c08705e50bae04382ea85db021c17642ef810e0bba5c0c0871f810bc604382f08b7b1cfc2de44bf80ce12fa0b1c06302c502ae04180aa8153020c05440af810602ba2e1c73f0b8516fe39f85be8b771cfc2dd45c18e7e17021d7c741075d0ece3a083b290ab02145c041a5810a06920d1c085034506a604281a88983019c26044c380ce130a25ec06709791fae3a08ff68fbf11e47f647b780ca3ed23c3c52b0ebd1df60bb8f5e81871eb40618f531efe3c147b6832d00fa08f43c38f2301e21df473c82fb0536115c3d2477d9efe1e1c7918f051eda37343be8e1508aa1ec675481691f2d1e967fd82d688ab0a7407881df047a01f4196805d021e06bc883803520ca11543c188ad0eda) (ReplayFast.packedGroup 6 0x220a7f7cfef04dd1c3619686a10e1a3ff413d5157a0de1e8a8aac5451f1d454e3508f8ea2a3208c393514d801e0a9c11e8207008a45348a7c2f5228d435e078823d21ad453607890d780fe115c3d250998c7218dc0a890d7031d1af675885451d6d0d5606480cb06561f543e6880921324522007c2a70536003a17cc2f50159003e153823d0656003c076835505f21af472c514b82ca44da8a4c23d20c642748a1c27905b641961da83eb0895366e07690cb00d600cc71b42f986aa003c07682a7047a0cac17c8165226e1af617d803320c916e62dc84a0876f136474286751d050be61aa800f01da0a9c11e805d065601fc87e8d9b05f20bec6a88e37021e00d486587830f0a424c831909d0eda413c13c907305b61a241db86bd0d3a119c29e84ad097e3a0235ec79d030e1af289fc5dd2269366e11e832b05ae1fbc849914286ab0d541538d9b21fa3b1c796c1691e591ef60c687bd05b5366e1aa800f20ce3c640278d9b01da0a9c11e805d065601fc74d810f219600d43c1878520c642743b6904f20e60b5c16d868905ea0be41fa913f0d79451e3c880a8a27f06b40c380a9110603f479585451e610d560078355054d443e849806e86ab0d540b28173221d0d561aa904b0f16432c87e914686ab44fc02780f9047a0174195807f04f241cc87e83b722861e0c3c2909d209e0b5c16d82f505f21d4c05481ad228e043c01a876d06aa04b28a3ce8b02da3aca8a1d0cb228605b474551458a4e3ac28a1d0cb1d6544fe8339007a1fa3b240b68f48885703b4865806b00723ab21aac689085503d63d887ee801f0a9c00780e701ea39646fc834f82d644da18fc1651c6d03d600780b9054e0cac07a831f113641cc1a787e9105e1c04798431f8d423cc207ac0f501c20a9c1aa8d311c4e401c027831f05ea02a405681cf0f0d0c7e06182a706aa401c05c823d06560b5c3f787f10fea425c835882f04f20ed487e8dfd02ca37ec087831f06a31c0c716431f81ea389c0fa80b501c21c241a8831f035a0894111818d07d6112c06e8585014e14ac3728b7e863f013c69880a901560c7c3f15007a00e14b46fd5007a00e38221aac171008a03d407082a706aa05ac70d913f039e0acc18f91418a5602b2159d0fd056544fe0b58e1b008a02ac899c52921fa441a70dd0fd1dbd12be3a2876286ab05ac87e8ec9200e3a2a007c2a7047a0cac1aa800f1cb2381c17d82d721aa1e5c8958e5921f6446c74d400f847a0174195807f226637e417d889b05ae1a743f790d520ee1e5c89e81651bfa079c08881510f421714257853d1c4244d42338471001e00fc70d513d9bf244ec88d8dfa906b20d43ab513382e244ca89cc7e5102e0fa2899c16b226e0bec8995137a1fa3902899c23d06560b5c86a879721fa3a2c7209131807606d404a511b807602521aac2a706aa446c703912b82ce448a88dc1710a5b059487e8dfc86ab0a9c11e911b1c0e03dc022852d216a0cac1aa82d68a5b011407b90951d36401c78c823d008a03dc02e832b00fe0bd418f889b05ae1fbc86a912b0a5a1e8405581eb03ce07547978ec70c52188c10086a31e5114b60878d9922561e840f581e71e5e3b1c3af86270c4214b41008f271e52010c2348774a2571bf47985123a1fa3b1a88dc2a72236447e87e8dfd02da38a288dc2a702d605dc887d0fd1dc144367e98edca20f35e43c38edea20b3a2c87ec3bf100b3fb482b8fe68c7b05ac74542b39af21d7a153c63d1e3620141598291054e3ccc024845701e2077c19590c11cc606c410787cf211e421c17d90e5812a001416b50c181ee01da82cc11103be1e4c3c7879520ee44743e9904d031a083c1da83eb089a112a63ac86b0c6e17ea402c63d1e3603c48608e0b18ea016407881df065601fc22b906d1e66013c87a8ea1100a0bd482c80391eae43940d680a901fa3d74876807321f31e0c3c4878b11061f4c40490f78426158c1ab50e588ae0164078832b20b6083c29e87d10faa20241ab870921ca424c03950e5809e43b4872505980b203c4195807f00d61e643c187890f1606b444187d3101202a4109835701fa158c7ae4805865601fc1a987a5100a001482c50f583be06bc01a8798a1e7149c05650ed899e3d7c7ad90e98b72439e23884a0a1cb3d7407e911ea1bf435416b50dd847600dc83250c18c7a3c6c07890c118eb398c0d8845705f60cac03f8c75000a1e92867c6ef0649432601e823b217b025485e82d6a1834304861c1751ebd430678d8457008a03dc07881df06563a840d7820f0faa20241a990b585ea425685187918f2202b2846c2f5035a428a836c07f05ee08ec3d2463d8c7a398c17d80e720da0acc0b88ea1036a043c01d80950f261e9c83b816b1d963f9c1ed812aa0db398c07382fb065641b475081b5007631d404a8793212642340358e0aa11b398c750803b01ce06d404a879320ee1e9c087816b0256422e76583d91fcd22fe0f388bf211315147b142b38566382a840d07f0ebd11d623b84750e7941fe027831f0a5e02b283ec3b503ea01840b58ecb00b6079c7f38ff90f3e14f422380de8efb01ac8298fe68c7b1df470582b30efa382c06190670c7a41ee750906d82e63d7a31ecf3301da00d4035906d035a18f4838cecb02da3d7a836c78b1012013c07c81f51b720cac05480ab05ea0c7c1a9844d1f76))) (q (q (ReplayFast.packedGroup 6 0x1746e38f8922c201ac7c787831006220a6e3c0eb03be07fc03e833100ba456c8aa8ea70f4204548258fed076a3b840b14809822a058a214cf6921fa3b4c1988809017203bc0718f891cea3e3c2148f870e0f1a9483987e9105e1c1a214cf8f1ed20cc46e385511f061a7483987e9105e1c0438484289f0715442618ee18bae3e2a404c23d00fa0cc402e88091cea00cc03587830f0a4274847904f05ae0bf40b28f3d1d4e043c0da876d025a025c23385ab0a12122c7c18d9b80ae1272404c23d06620174404869d1b363e341ab8f8f0d4a3e1a6cdc07d03d6366c2a68f8e9b371e6c44190870f060b5c03582f5006a42a475348098662226c83982f5209642a43c58ea7006a01aa401c331018215348b08f8d00d60d5c3c1869d0dfb418c8394043801e3d44151800f0dfa3c7c7a88f691e0643f4769804301c2039473a8167008a3da48a9914f1135010e7a88f0321fa3b4c78f81df00fa059c753810f02ce3a9c11e83311006010c3f38f869007454c5744043847a0cc402e91551f123e3c2a68f8d06ae177434e8fc120e6119c23887e10ee2010c7c147e78a963e3a37ec00f1ea203fc37e8291052a3cf43d2c04900ed1bf60078f691ea23c0c87e816b1da50a9e17e83ce842701040a7c3a5025503c623a84a0801f0a9c0078efd029e3c7410980f11c1d0a6e01981b10f3103c6196829b01e2115c896880285f3149c17c42139dfa3c74196829b08ae084c8b28fdd1d9d0d4e3c083f68427077c07887b520de20243e68353041e0bd40d681b1214639aa0a7c2a7001e0a6c77e832d042603b40a78e0e84270a9c0078efd04261bf23c8c5591dc11bf614d8e0f065a44b435ececf02da3de22b1c3cb078e1cf22b0c559227d1156237883886af156422a432b80fa0174018804d009e01440358ea31e6a3dbc3c2810f04720e9482787d90ee204bc246825c84270a9c007829b1dfa0cb40a7c14f0426079c073421382e23a8c087821304fb09f43508f7c84271f947fc904d01cd053e1df80e782d63b3a007c2a7047a0cb40a782fb05ae1fbc84b909301ce022c03f800f05361e947f68457077e3bac75f81651b3605ac701400f854e08f4196814f05f60b5c3f887d301ce003c0ef81b108ae083a0a7c2a706560a6c727823d0186053c10380f108ae084c0f08ebf0ac2380c870829b047a03c403f84570f4a0bd48368ef1065a3a44865878b10120d5c2b180fd1e1a1c3c7894563809e081c8a3456182ce01fc3d282f5214641b4778804f01ee1e42109c0f10536115c8368ef1009e08f403f87a505ea1bf470182131d22158406580c901fa3c3435e806b00e63c3c01c84cf1e1243a4785421381e20cb402e803521961e643c187890f1606b444187d3101202a4109835701fa158c78646fd853608f4078807f08ae1e9417a832d00ba428c3f381ad212e416c10790730faa20241ab86fd1e25053e153832b0536393c11e832d1dd6053c85482f502ca0b5c75f8fa38fde0efc3d8414f8656393c77582a70536053c7018e9121961e0c8318fed077e3b7675f816d1e1d053e0a7842b0536011406080f91b1208f419683bf1fda1f843f49087105e0b5c17a80a9015a073c3c38f0d1e261c3c381414f85360cb40a781711c06059407690551d7d053e76e80ed029e380a76ece91053601fc196805d029e380c865878320c6220c7f690730a7a0efc34e8ebf1e2615342a58f111e1611562ee84c2829f053c215c16b1d7d053e19683bf029d0cae153800f06560a6c6a89137085637e422a8eb59c6e05a4742442b853644dc0ef820708563ace0b390fa88570a6c0788457065a017482d820f0fa21f5484b880920e60d5c37e8e868657003c15380c321ae453414e81df01e208f403f842b009a3acc22b87a505ea158406580c9019a03f475a86bd065601ac0398039099e3b740b48fa31f5e3ea4770c47122c53b7676c8edd21d23b8275acedf02d23eb22b0c457009a0a74078832d00ba02a405681ad03a2416c10787990a7a1f443ea80392126425c404807320e60d5c255869d0ac23ad4293852b1ba21d7a75acfa11fae3e9a759c29d21f91af6078807f065a017487b456d8ab212f2215c29d20ce077c078823d00fe0cb402e84571fee1e9474f82f5009e1af407e8eb11d660cac75a90f908550cae11e80f100fe1e94196805d0ada197419582128d7b115c05480ad035a416c3cc86bd0072149c756514d8536077c87e8dfd229a06bc6fd8e2982d238a289cd1391fd9453622b829b01e20cb402e905b041e1f443ea9097101241cc1ab86fd1c59435e00782a721ae45348b4829b03be03c411e832d00ba059c22b905b0fce083c84b87d520e620241ab86fd1dc945a6153829b21fa0a9a86bc00f054e06b485182f50536435a8b3d07722cb0efc7f3514d81ee0a9c14d914ca1930bf486450bd8066038c85e42a79de60a9c7a651638bba12f28b0c0fd066208f402e803100723e0c29380ad05ea0b5c44d87ef210e1a74849879b1fb201cc2558f86a2b700d40ef807d22b5457e7fc8778a2bb15442c0442981f210a28adc0ef06620174035878322aa220a8acc0fd03a214a405550df85ea437a87bc7830f121e2c44191490fa6202422690f68857038406680730856133c7578ffd88e2174425e455f88e212721aac02d093d0cae070805d065601fc3e683550abe) (ReplayFast.packedGroup 6 0xbd41bc837d0522209c7ae88bf8e221d7a413cef3117e059476548019b7201ac148837906361d7a335c8031de6382c22d81050fb60d0407180330ede1e0c3c28837211e025417a837906fa0a4438488011eba3d8c33580c10e0519ae88e8ea1021e382c02c807d1106063c2a6854b0bea3d847ad866d0cd608040bf47b380fa4224441476f81c600cc3b74671820a07d422d82350fb60d04071803321923ccc3388785211e025417a837905221ecc400c8bf20e119c60828db900d60a441bc831b0ebe19c47af47db836206d483d8f1a8edf0adc0354673859e382c0a78e6301c600cc7a68ef3001e3d4c19983f303d21dbc864877d0f761ee4799878f0f060a4404a809700da0bd428488271d423b4c7ae867302123c6c4008211089a196c1bc80dd0b0119ce1678e0b1e9a3d4c199814f1cc6038c3b790c91e6600cc779877d0f0601b43dd82910f1e025c04a82f5104e3a847698f5d0a1207a402c807d1b72003c082867301ba14f41bc879f10561f6a339c1050b02160c38886729da7014c26a90ed1ead209e3be87a3021e0f5c095812d046e0e7c247826b00ae3d5a3b7cef31e9a0b3c705814f1cc6038c0d881b51e363a847a981e907e60ccc02c876f02ca4484217476f9ea607a41f9833300fa209c4159061210e1e7c16d800d032a17d43b748a98cda08d23edc44d1ff60594890476f8a7a3d8c2a2854d1eba3d843368ff50ec9053e1678e0b1b72003c07d814f05221dbc1a082ad1e6642e40278ed28edf3bcc7a687db1e363d4c3b782cf1c1603ac7c147db8ede053c148800f01f60b3c7058f4d1de636e445481cb039e3a8401a8f891ea60d0422d87db06f13e26087877d11761e8c11b823b02563ccc1cf8f888edf053c00782cf1c1606b43b748a9859e382c0a7800f0edf42e41568f32829f003c07d8083059e382c7798f4d1b72053c78d80eb0ede1eec7a98341115200dc01c80351e663d5c75090b91b8f41fc0e8875e915303ac0ef805900fa1e64035844d0f061e24849906f223a1f4c1088dc71d9604444548fe7031a063c31a83b507d63d847c3c2030895371e03181ff01be14f4401879c961f18ac3af47bb8efa1e0c0358003000a22ea3bec3f30666447484e8f87001a0b6a3b7c0eb01f606b40d790b91d423ccc02680a905ea200c86e414f801e03ec1678e0b1e9a3bcc6dc8dc70ede3d4c1a0845b03ea12347998037029e02dc0778f5d0efa072c75083cf05ea0b1c1bc477d8efa08d2246c45b068203ec85c804f06322c3a0a7c06b0f0a413c24681cb1d42043c0a7476f81f6382c3b781cb1d42043c01a88bb1f0e08ec3dd8f332126013c18c806b00e202b40778f5d0a4e135c7ab4f89809e0c641354f8787e607a40c64dc7801e03ec1678e0b1e9a3bcc0d690b91e661dbc7a9834108b607d411a848d01de1ece7ae877d8cea3d7a246c1f5006e08ec02c806b091a3a840b2877d1d9512363c287d9209e1e0c03e810f074a1db412c825d025e0bd42468dc68efb01ac3be8783076a427422583eb10060b6a3b7ce0b21723ccc01b80fb1b720ccc1f987b30fde424c035807101de3d743b78ea1215201348ac87db863a1d7a3b7c7b30fde1f6c01b823b021e0e941e7876f04ba0bd42448dc7815201447ab42cf801e0b3c1578dc69f070ccc1f984511001302e37983268fcf1b9460547cf886a037a214c31b0dce1ce412283af04e10b3e7798f4d0fce3c6c2148e63001e371c07281b103be08ec01e82fd2192025416787930f2a3a8483b87db0fa6059c12c908b041d10a60078ef31e9a1f9c78d84291ea61f3c05b90c31b723b84799804502023a847b4c041216a0f3a78fc3410406442a3e7cdb91dc23ccc40187ce859f08ec0878041074a084c3d187ab223a1f7441282cf04b13b86022834102020afc85c8ed386320dec0568dbb8de23f2a3e7cee11da608ec0ef8dbb021e084c3de87a3209e0fc4837911d0f9e063c10888b110d63ecc0a88ecb02de3d7a770c1af1da7430c750470b8d1a1b9a214c33307e611442148e6303620394400442988a20fcc19981011da610a475081671d96448408890d2885301141f9810f104a1c2c45d87bb1e6608dc00287a7057e10a2769c45107e60ccc0d681af0f663a843f88167105644847fd480183be41d23f3c00f1e9a3bcc40087e71cc605c47508ed3016e371c153c03b054d3b4e0da88032192371e7ef8f328fcf116c1a081011b7205c475087e7016e371c7998ea7857e42ea6e3c04508b60d040808041079e0bd48518b0f815a0df40e786f10ebd1f9e3f38803866a3d8a3f3cef302d63b2c08881e700b601840fa808301be14f403e879f20fa1e84835844b21aa0fac3f387b290033d34779800f1ea60fcc4018e6310023ccc15f816b069644842048b0e900308ec1eb880090073bcc7a981e91e9a0fcc007816b02e23b2c8908ea10222413438587af1e66418485c87e7835a0632385c23b0666043c02088bb211a0f3a214c12b06320e7c13540c38e1641cc3808043905e1fa2007c00f1e0601f47b48f510662017406180431c26449487e8ed303fe10a478f81df01d61f9c73a8033036201ac3cc87830f0a1e242268883211e1f4c8a4853d012e084406585090cb615742c08f888fcf03ac0ef807d066201744018f870fce220c3c1806b00e645842678f88900703ac0ef807d0662)) (q (ReplayFast.packedGroup 6 0x1ee43ed8c750ee635e477087e28ee73d6c041806106820cc403f8ee304063d743b98111213208448b387d09ebb37a414a8ee11e953d6e6cc8ee11eaf0a5478c4ee3866201fc02e80df0a7a459c3ce4c75866208f40d682b721720bd416b87ef20ee45943f1c2951d911f6e04187b900c20d04198823d00fe01743ed90fd1d8e1ddc3f187a10f3e435443b87d305ae083c17a844d06fa1c243818ee48fc7080c771854d1dc91dde198807f00ba037c29e877d089a1dda3edc0450f720d04198823d00fe01740d682b701560bfc17a831d04060b5c843879b21fa35e477185430fc6386a3dcc1df03ce3b1a3bcc16b0ef11df6198823d00fe01743ce87a1212e43548a1477983ea116c1a083310ef206b431b8e411af2072c2468e8b1d92043c14a821322921e8a31bc1f508b60d04198823d03ce04443de83eb08960ed440286371fcd1de60fa845b06820cc40b887791c823a2c85c90a31d920bd414a8f7e8ef30cc411e805d03ce0bfc89b91650c6f0a443d78379210e157617a82d685ff018403f80832146037c089c2f50a7a4282001c14f066208f403f805d001e044c08080fb020a04247018e151c0e37e41678e2707e606c43dc87bd05b61df41088003210e1e3c3cd855d012d044e0a78331001e044c7828e030c6e3bac0f18c751c9e0bfc75f87db037211be0b38e9085ff31d472786371dd6078c6c58331047a01fc02e83c11e9a3a4401d81b9115a04343d787b51ff21de4847904f210e412c3cf90e5012e04b413f82ff0916164434484ad08de228a7a6c1751e1d34ce198823d05fa0b5c3f79097104e3fb263ac6371dd6078c1988191035a1f6e22883bb0fab083c3ea882d085918de3ed86370fe710ac1dd81cb1d2207b4086904d0f6a412c3f3c2a31fd91f6e0c886379c9e10ac1e081ed039b07341ebc1711d210736198823d00fe017401d810d209a1ebc3da8ff90ee2412c3cf846704fe14f4256869d097e3c2a0c8c331047a42e48518ef105ea0a5416b83bb01e9044e0a78331047a01fc02e800f039a18dc167867307ae34cc70a8e0707e622ec3f987b905b6044c17f82110fe2421c835879b116231d40c843d7866243241eb8fdf1e810f5e11e83d721b21f6a339c08b066208f40d890fb1c0e3c8c1f982db0fde41dc84181671d8d18de11e86fd0c6e38541eb90d90ce518de19890c90c6e3d040248f4c8c6f08f41eb90d90c6d1bf60458331047a06d43358e1522760fcc16d87ef20ee420c0b28dfc8cd719ac0b88ea88cd70cc411e83f305b61fbc83b90830c6f05ac0b88e8a840344847f641cd829e0cc411e807f00ba19ac0e682cf0dfa385470383f321b21ee416d8dfd04221fc4843865b20d61e6c0c885f50c6e38ac1008e210a9638b237ec6fd1cf23e0c72c46fd829e003c7ab81670fce3e6c3f38ea9021e011403b833105220afc37e4f578fce01147658ed48fcf08f445d90d9021e1f6e3ed81671f063a6a3edcf831d8d0736335814f047a073470a88bb21b2043c339cdfd02ca37ea0e6c66b029e073473c90d90fcd0736335814f066208f400781cd0fb6072c31e86730fde0b5c17a8ed301060184198807f00ba079c87e879d052214f41bc821b01bd0736022866b029e07340e5863d1e9b3b2c769c16b1da91bf67a082130d421bf43d14ecba1fa209e14880768ce741dc0b587b28c7b08f445d90d9021e18f2335c14f066208f433582cf0ce6385470383f305b61fc441590f08ce70cc411e8673035a0cc411e90a305ea0b5c3f79077104e3c8c0d78ea91b73059c3d94827835a428c17a804500ee08f419882d70fde425c148880387763fb2335c66b035a053c198823d00fe01743ed8e151bf20fcc0f4808305b61fbc84390770f36420c29e8dfd1003018c88a47db829e0cc411e800f0fb639e41f982db0fde41dc84187e782d639023edc331047a42e485182f505ae1fbc83b909702d61ecc84191211d920a547f647b3a2ca3b52335c1ad029e003c0e6866b1c2a37e41f990b9056e382418e835908121b9414a8b1e8cd70cc411e866b0ce739e487d83f305b61fbc83b908302ce3902335c1ad0ce50b3e0f481df1e450ade0d690a30152381c02681af1bf507360078331047a017433581cd01b208d43368768839b003c03f81cd059e19cc70a82b71c5919ce851804506b201da0e6c00f1f2a389c74181cd07e605ac18e834b224210243f3466b866208f4226835b0cd639e4338c3f303d20eec82482da8cd742e48518e091c2a0a5485f42cf80fe39e474382b787e607a42a2909e839b389c8518e82829f3d34401800f1de63d341678e0b029e398c0e68f1b03be1f6c071803300b201f48648f33056e04247ae866b00da1e0c3c287891106423c3e980970aba0842335c0e30066016426a84cf1eae3d6c02b84710f66127c3c78509012d0ade7a6800f1de60b3c705814f1cc619cc3ed80e3039a3c6c0ef803300b201f415b87830f0a1e24441908f0fa614f404b82110a12196c2ae85811eb90ade15b81df0fb60d04071803300b201f403582911ec60de417a90bd012a00343c78795223a220c3e9818f0a9a152c10885f51ec23d6c32d82030402416476542b783be1f6c019844d056e1e620e6cf4d1006003c7a682cf029e398c339866b08b604147798e0b0fb60d0407180331b7243243388f33039a20043c2908f012a) (q (ReplayFast.packedGroup 6 0x44e78281131dd60a8407d8331047a11441dd8fed0fc21f9482590870fa61e2c16b820f00d60bd40d680310151044e7828331047a0a841dd8fed0fc2412c843878b05ae01ac17a803521523a42061c7450c8e1d9a021c003029e003c02180fb020a030c79182a121fa12b43d640c3859e0cc411e83f305b60a840e640438006053c1508003029e0cc411e807f00ba003c089804303d20b3c0618e79006601ac3c18785213a423c82782db05ae061c0c582fd02ca025c3b68f411d521424233812d0b56122c6cd8f90818707a46e682cf066208f403f805d0692022c06190a91d52043c01a806b0f061e14831909d0eda413c83982db05ae1a241fa83f1030e04b42c8877b0fee084c1854357839e1d7a021c14f00060cc411e8043039a0b6c1f98e79006601ac3c1906320e61a847cd42ffa23a0bfa0e6c33100fe01743f790872126425c3cd806b00e641cc29e8039006612ac34e8e7d1fae3a02021c00f029e000c089833100fe017422a80c3039a3c8c2568ea9009a02a40e88043098a1e0c831888320e61a747cd854d0a963e641ab8f92898b372c035803921023e42021c00f029e000c22a81130662030c0e68f23095a3aa402680a9035a131405680431e8243ac3c190631fda0f6429783810de21b9409d8b0a8a5f01a416344c5866201fc02e820f0f321f443e680392126425c4418f9100e641cc29e84ab0d3a3f5c7c944ad821e43d401a81af00d61e0c3c29063209e3fb41ec812a88df1bb437341cd80c60cc411e807f00ba42a4754810f006a01ac3c1906311061db4839853d08ce12b47c984c51f3617742a68f98808711340e68043217e39e414d8f228087113419884551e4643d475480c300851156198823d00fe01741f987bb05b606b43f790872172424c84b879b21d601ac03990730a7a00e4255869d1e863f5c7a242ff821e06d43b6818f012e04b434484ad0b2a122c22a41e1844642e20e6c44d217e05b47cb4113866208f40e68ed507e61eec16d81ad0fde424c875806b1d9200cc08941cd866244b2089d0b91c81030e17a831921ba3d02021cdcb009a02a405681ad03a21e643af80390a5e3e42001c14f001e000c0218e03039a044c75f81e1018603040808331047a157483986a11e25030e06081ff020201841a0833108b63bac0f28f110186059c37f80df0ab23c4c78586a5113641cc17a87e91d660dea061c06106620afc778846f1e3e3c4c78686a10185078608081ff00c20d0419882ff0efa14f406f80831c9e078477882bf02d6059c37f42ff83fe04040308341066208f402e845b1dd618e40b38e910dfe1ddc0d681b905fe393a37fce911dd6020c72781d30372231a31cc45b1dd604040ff806106820cc411e807f00ba0afc778846f01be1ddc29e81ad0f360bfc8438e4f05fa0b5a237c0831c9e0786153846e8227044c0e6c2951fbe3bc2089c101066208f40e680c103c23bac22d81130abb0d043f087e9210e20bc16b82f506fa1c243818f12839b04040308341066208f403f805d0aba1bfc0e68eeb077e3fb43f087e52096421c7fc87d30f420b5c0a9821105ea18e41bc8f11057e080c778877705fa020c72741cd8dfe0404030834103ea1df429e80df0106393c1df81cc8dff113422d8eeb041e0efc3d887d08abb04041a08331047a06b437f8e4f0ee61e7c0fa8eeb03723a44023855c8f3f1dcc0d686ff1c9e04040308341066208f43be853d01be004c2aec3bf1fda34cc3f08ef1210e0afc2ae4773835a1bfc727845b1dd606e47a68e908dff0cc411e90a305ea3e8c16b4113877e3fb2021c3410086032408080fb020a04246fc8e071c4e06c415181df0dfe1134089877c8dff077c198807f00ba083c3e6888302271514716404385461dcc0218e0703be0cc43cf8dfd03fe018c1a081131bf206c43bb802701a61bfc22691491c523b2a37fc1df0662083c3e8909720e61a7435184bf1c41044e0ef8331047a01fc02e80830eee037c08982b680871dcc11e83310f3e37f40ff80630682116c715804305220de417a82d721aa1e5c37f40438ee60cc41a0845b0f3e37f40ff91490f1e018c71580430e120df417a86ff82ca44f2021c3311c5a1a8437f804320e53b2e00980250f461e3c6fc90c91c1237ec89e810f00760bd4095839f04e538ae22d8d3106820cc4041848d01be382429e82950efa07ac71585591c5a3884352889b20e60bd43f4837d1d6720bc38487008f3f0a8c87e455d8aba0de23b9c3310ee6022c3cf8ecb1d66432415183411e923d6e15f804902ce074c54b84290fb60dea7a4c16f1e913ace0458eb29d971e7c1988ecb21920a8c7ef8ee3a1fa3b22765c08b036243ec76380471d951e7e0b5845b06820cc411e879f052205c41bc82f505ae1fbc86a90770f2e44c463ad1651d151e7e0fa845b06820cc48a4878f0ef2432431b8ec9057e05c41bc8e8b05ea446a3bcc1b502e244123b9c7790ee61de43cf816f1d091f6e37586e48f3f07fc0308341066208f403f805d0106037c29e87db05223d6c0ef82ff0f421e7c0d690d50fa6083c86d82d68fb701840ff83410106037c29e83310fb6077c0f58f2f1e3e15647988f2b1e521a9406147db80c207fc1a0808301be14f40228331047a01fc02e82ff0f4206b486a877705ae0bd4056862f225607523b9c773226e0a547ef8e5c8ee7) (ReplayFast.packedGroup 6 0xa842108efd0692043c01a806b0f061e1488e908f209e00340c5812b025a0e8c1d080971cd6025418287f7212221ac1fb818d032607ac2c785fa812f3bf4150803500d61e14827800d03163cd43c1906f22ca3b3c849834100fa370c02e808301f612342558f1d0a7a077c02fc2cf0f390036150803500d61e143ec81ad036a39ac07d832b217202a479a82f504724292002c03d00063bf40a7800f1eda0cdc15083bb00be44b476781e90692025c75180051cd600cc03587830f0a4474831908f04f200340c38095031a063c1f68fbe830f06c40b28f1c800b0cdc15083bb00be3cd418c90b9215206b478e84510f32083c00287d1212e09e204bc33705420eec01a806b0f06418c13e405f847243ac8288278807b000c0a7800f1c1e061c0f083411c1e040477e831f1cd600f402f837906fe1bcc193809702ea3de204bc0491dfa39ac04b82f51d4610a401d8a97012a074c3c9816b20ee45947674097836a06c475181711e39017e77e8e6b06820404226845b1e3a077c0d8820f0fa21e9c83b91651d9e059c7ad8ea303163cd201ec2bf1e6a0bfc767805f007a08e403e805d021e0e940da818b0f461eac3d4876d0fba1e54233825d012e1a642848f6f0096127a17fc2bf1e6a08e417f431f9c1e3bf418f81df03ce039c78e431f9c1e370c7708f3501060d04080831f0956131402f853d00fa017408782130f460b3c44144c582d63c740d7805e895b0e3c1d6431f9c1e370c7708f3504723b3c17fc3bf22ca1ed48258279059f0ce47be4187801e000c707814f030e078614a81e4830f000c7b6800f1c1e040477e814f0776061c73582cf05fe3cd415f81e106f20c7c1acc049057e05ac0b8834b08522c5a0f0c00f0006053c77e8f6d059e0bfc79a82bf1cd60eec080844d03c23c740d890c51eb63b3a17fc3bb066e08e413c87e51ff2420c767811308a205ac78e42cf800639ac7b6814f001e0eec77e8f7d059e0bfc79a82bf00860c7e78e81b108a2431454888071d9d010e02482bf020205ac0b8834b162e10a402186e485ff07a419b807d00ba08e401e82790fc21f948258ff90f42420c2a2854d0a963b3c7bb8f7b1ee617747e0816708ce3a8c0878770859f3db41dd81e9066e11341af81e11e3a06c43ea41e1844605ac0b8834b1d4606d454741879c1e3db40808efd030e07841678ea71e690b3e04183bb03d20cdc030807d00ba08e4089827908a21f948258f1d1ff21e84841853d222a3b3a0f0ce0f03c207967ef8f3483c3383c02283bb066e040411c82790fc21f948278ff921063b3c03b816b02ce0d6475182b70317043c10941879eda3bf422681131e6a0784230411387760cdc11c82790fca3fe440b908307d23b3c1d2805f82ce3a8a021c6eb0701000e0a7800f0006010c02f81131c9e0a840198d8b08420cc411e806b0f06418c84e8fed05b60b5c20883891035044e15080fb00be362408981870f0643ac0358ef1007200d485c8f091b8e3a420c3c1dd01f6020c1a0833120c645247f6907308b60efc7758ebf03ca12ac78885591e261a94785411381f6020c1a081130f0643ac03580731de200c401c8319015a3c2429384d91e19044e198807f00ba418c4418fed0a7a0efc2558ebe80bf0a8408981eb03be0cc411e807f00ba017c0c387b91cb23cbc019806b0f06418c84e907305b61a740c5876d08ce3cc435285611e51061e167805f8226079c0f581dd06820cc4041818700be116c8a4878300e60a6c03182ff1e3e13640e642ff9e9637a4246429b9dc635e424641cd9e8e3794246405f81f6020c0f581df01820d0419887b91e5e018c2558f1f0ab23cc47958f290d4a133c02f9072830f03ec04181eb03be07741a08331047a43ac3c1878520c642748a4904f1fda0b6c22d83b5030e062c3dc8f2f042612ac32a88091d35044e1508113063e14bc0e68033006a3ad20e6c341047a0cc40e684c50f06418c16d87530a5e07fc02e807f1106452422690730f0a413c84783f5095a0a6c17f8f2d1d3512b672c84ad1d6914be19884c50f06418c83990fd0d423b92262c06b00e600e40198e7d226e115626884d91d023a1474184710bae3f0218fc113059f0d04198845b03ea45243c1806b006600d418f91368227044c1508341010603ec198805d00fe0b3c3c188830a7a12ac11e909d05ae0bd416d83eb0f121f4c831906f1fda0ed42628455095a31d222ac341010603ec29e84ab009a02a40d6820f089a0df4225820308a913168968ec68957018c0ff80de88ab013482181d1015a06b4378875f1b3235e46f4821102224262167c2a121d603ec1a0806b00e600c401c8035059e115485c8319015a0dec31786f10ebe1d04136445581060cc411e807f00ba3b8c78c806303fe037c3bb853d035a1e8486f80a8859f03ec1a082cf21720c640d680ad0c5e115404184d90956018c0ff87771e5912ae198912d220d115675684d922890b3e07d808306823b8c78c806303fe037c3bb853d035a1df41b280a882270d04198845b03ea044c3c182a52291044e0fa845b01f6020c1a090eb054a01ac3be80350a7a037c0318ee3091a42e40e58d668087000c021800f029e044c78282a11c9e00cc035878320c6200a089cf0502260a840f18eeb059e1e0c875806b1de200d485c81cb1d210b3e198823d20c642747f6842705b5))))) (q (q (q (ReplayFast.packedGroup 6 0x25e1a081f5016e116c8a48035021e1e8c0348097035a084a04bc1f508b60d0404180b701c208d433a817f095615c404b80ae825f043c0e6818b074a0f3c0d6812f04ba0bd424980a900a23e820c3c1f50682020c6b38eb1091a22ac74f8eaf006e01c475b84cb0d4a3ab444d805105f103d623a849c801b000c00280ef01d6053c11e80b3016a02dc02e800f001a3c8c74d8f2b07e6043c01a82db0f7a1fbc0d69093212e1dd485c84671e320a5c038907309521a740c88f28801b00140a782a10006001407780b3016e03840a7800f001a03d40878035041e372c0c98187009e3d041e782f503c20d5c38882230701061e6e580b701c2061c1ab90b90152025c7a04193806a08f402e8193009e01447a08f91074a0f3c17a81e1035a074410941e19b9602bc294878683a31e8c3d5904f0eda1f743c2825d091201c20c9c1871b9601a41638357217103d611e80f51d5106462a884be801b08f407a8f94800b000c05a814f001e0014701800d1c9e039477582a307ae07841df842a801b36240708045001a05c477580f304123c32006c00d1e0a011405b80e11d2206440c9800d1e0a36247708ef11d22010405b80e1079e0bd40f441919b123b847788041008a020c1a0806108b607d406f8295079e0bd4056837d007b1bc42b98712801b00f40068e4f01ca05c4775400d807a03840068eeb01e63c340c881d11b12011c100403d816a3a4401e8e4f01ca3bac1dd82a303c33fb43f28ff902d63afc086904c807b3a440068eeb1fbe3bc41dd8451074a0a5489c400d8fe60642002c003029e003c00282a3007a00340f08df901ca14b470341e1854605c40b381e0801b00f400682a31a62013407090fd1bfa059470380f31c4e08268ac8201830e1d7a006c04d0326059c006419381c2209a006c0e1001a013489180f31c3645641598187863a4502006c1cb001900f61a0823d016a02dc01e81871bf644ec6fc810f01ca1ef470383eb08b607d422583b50326425c3f34187868208f405980b5016e038402e818721f609f408787bd0ea60fd41f882a303c23d6c10080e51cba01040c587a3223a418c3b6818f20e616543448fc2840339641538f1883c344dc0729122830f05ac22d8341047a02cc05b80e100ba061c148837905ea0b5c3f790d50f4e41dc3cb8c75021e078407481b5007618dc096877501363b7c2458fd51db107868b28e40830f02dc07091370ef218dc74582a71fbe3b2201ec341017202dc041803d030e381c0798e27054643f46fe81ff115638b43838e20832702e405b80e10fde225416b82f506fa1c241a841879a6212347048295223d017e449886f0bf500f60708045104e038405b803d01060d0411e805f03fe061c07981e1115607a417a82d711361fbc3f8909720d63fb41da820108960fac4128192840301141b2807683d3011484a41e1808a02dc0708eb11bca3b847b48f4683273adc3528eae830f01146cc8e9b1dc23da478c405f847a02cc05b805d224603cc70d8fdf1dc6017c87e8e8b0316043c02087a320c61db483984670d3a1a8c886405fa1fa017a01ec34108b600340d68637007a0a440b590bb0fc500f600681ad0c6e116c0fa834122921e8c0b5829b03163a2a006c06101060d040fa80df08b601140b58235214602ac313831d0ae20acc148871306fd0016001814f000a003401e8193059e061c6fc80e51c0d064e01e800d000a053c11e8003016e064c70a8e0707e60b6c18f87f0832701340708187104e43f40b38ed4830f08f405b83f321b20b6c3f8882b02ce3b1c89084511ff500f6002814f000602dc0b88165007900360028123029e08f400180b7001e064c339800d1cb239e41048670801b003c0a78003016e00140d690b9001a382414a8186801b08f405b80e10246064c15b82f505ae1fbc83b8db9047a0b5c3f790970246064c33981ad02ce00341004193835a1bf43358df9007a064c0c34005829e08f400180b3016e0384007800503c207a417f832b1d523c8c08780f31f2a3f7c7a08295008a08f402e8041079e084c17a87a3015a418c3b6852720e6119c7c8869d1fa611a47c9432b847a0fcc45d82db021e1fc474d831f905611441dd8ffa85ff09f408788bb059f39e40728f2284fb3a6c0728e3683d3053c11e800f000602dc00281e903c1083e11e80f483d318f415190fd1da5078670a88151bf500160d6800503c243ec85c81e9035e3d5a0f4c2951d3d078600281ad0dfa00340c9816b1bf1064e85c816b052a3822006c23d007a003411e90b921460bd416b87ef20ee1ecc84187e2801b39e40068e40807b08f470a8dfd001b0fcc84190af05b500160d68187001a1bf400290b9069d003611e80f5007900160c381ad0dfa00140b5800c830f08f470a80f587e60eec07a82da801b3b8c00691370082428c04bc2f5079d017e76381af1d1500f675481af1e45003670a8dfd07822012002c66b1bf5000e001800f029e00f4002800d1d463bf4150805f1cd600cc035878320de45948978ece80bf003475182a106823bf46e1808301f6025c0e581d11e3a017c875806b1e6a00e48408f6e80bf077c03e805d0f06424c83791651d9e12ac29e805e812f003475182a11dfa370c07d832b217202a40558f3505ea0c7411c803721d61e0c3c2906f0fb2459412c8ecf073e0454587814a801b) (ReplayFast.packedGroup 6 0x28e4539841d081e105419b88eb138627a4447900310e606741358a5686af067c540874f116222241ab419f863e0de40cf89e90ebe1d041f1897c833f0c7c1bc8351033e270c3af875300fa01fc3a0897d074722c41c3909107f9067e0cf82a286a30e8c3af874106a225f21d1c75f0e821cbc4be840f0836270c4a882e508090e86439875f0e8225f44528351881e10541a8437980fa020403d837911d618b4311862f1472295c511826b10e2213c1d0437986f227a420c82db0f8e1f2c42783a314ae1d443ab43a3810201ec3108a23074314542b28a0886f3067c1bc82a313850e061c8840486f30c7c03e808100f60de4208841312a223ac31686230c5e28e452b8a2304d621c442783110a2a2a142ad837f86da1c5a1bcc753033e01f403f878107f60d3e210876486570e1c1fe431f833e0c7c54282950dd61bcc4448a810e9e0cac458431f833e0c7c1a7831114461bb41acca8106af0cdc5394311810201ec188434f869e29ca1a8c9c3086e27a21a7c8530ffe214403d807f066e2a043778951069e2294184875304a2095c4e187eb12f90d3e377832b8656254219bc08100fe09f218fc19f010201ec447888d10a20c7c37a86ed12a22a043a788a30657104420b89c313d20a8e21b8764833f1d1c4d18735033e270c151807d00f60f841ee892112fa0eb41d78263024604ec4a888eb083e0702151c3890ea601f403f87c30f9642443ab83e107be0ffc208892113d210844a881cb86ca117a0cfc2a30e8a29243a389a30e6a01f417f89e9086e400c20287b7056e295c0cf81a102c6072a18fca23062315a428a41cb81020f841ee892108be072c4be8311067a1b743f5825f05d90bfe3a383df13450be63b0840685b701f403d82ce85471d1c4d182a307be27a2167c419054f08340df42a38e8a29243a387290e6a01f415182a714ae0ade31a8fe1056b21b443d90b70cc10a9e4d18081054e270c80184050ebe18240cf81a10f6e058c0e5c1cb22420efc7a942b390be16bc24a8a72854f0e243af807d00f601fc31188eb08260ff441087c9216e06fa151c74514921d1c4d187290e6a01f4040807b00fe108421d843d086e270c1c483ff104221cc1f08fb307ba248452b897d075a0ebc3af805304c6097c099813b0c4202c417581a31c910a6e2a9857d01bd0a56040807f0dd629cc540827d8d0a1b6a13cc6ef0ebd09ae2c7860084bb213c3e34259810215244414213810603e406f420f8c5e402406f808303ad082631086188403140c28384731fc907a608388a8812b07dc083910880b700ec02d80e5012a22b40f2d06f0f1d02560dc809483c71d0413840ed807203b415a84d700dd078634686e083a318a40ed41cf9d0e1a9474041cd808a02aa0e5d1211da9069e32685a10c25064e0fc811b0345063637a8538830f183442a414f8cb204be3a28764825b114c0f187988257168430e863f0c25044e08b81f1038a068a074c26d04de0e4c1d740e781d200fc288809881c3068c0d3811f0c2502d602a85b8812f1a54893405d8c5640e2020c62d0ebd003e3a38762801b11f423d873c800b189c2984003801e053c00180e1016e00146e1800d1c1e03ac07780e31e3a3ddc735812f1dfa370c020812d1e6901067518035010608e414b8041068207d44558f7309a21a8c0388043a0a209ea020c29704723db435e83c12106415c13c400d800a000c05980b5016e053c007800d1e3a01040798f7701ca39ac6e180e1008a0822020cf1d1dfa371402e8ea31fbe043c0d78f35047201040c583a50f461eac88e90630eda1f74412818f0b2a0a5411c827904f61a2412c838908220eec8a883f6801b05c40a78003000a003473582a31dfa02d405b800f1d4606d4021834108b607d40f2810f0472062c3d1911d20c6063483282788087001477e800d1cd63a8c0da803b000602dc0a7800f01ce3db408783c121061ebc3da904f209604ac13c839f046e08e479a82bf00920d64135400d82e2003c0a78003000a0a8c77e8dc3016e3a8c0068ee11e6a01041d28043035a062c3d1906f22ca039a021c23902d6428c76782f5012e4592006cf6d07763a8c0068113035a010c79a8239031609e483187a2822705ac85c90a31d9e3cd417a9083047201041d2809784b21f743da400d8446113485c81131e69001600180b5016e03840a7800f000a03ac07780e3001a36247758f0d1c9e025c748812f809a082204bc2a1010600d404b834108b607d445591491e161e0c2688070812f3c1404b8edc825b42e402781cf0401025e1e0810d1fda415c826400d8006001407180eb016602d405b80e1029e003c0068e59012e0a848a54097854a38dc08780971cf207d422d8341006a08f402e91490f061e8c0389137025e06b43de812d07d6112c1da8fed0fc21dc424384551cf904be0fa845b076e08d204bc2a1041d0036001800501de03ac070814f001e003402682a1012e36641048f2a812f01340e58165015644cc70d400d800600140a7800f001a0a841a0808301de03ac11e80b3016e038402e80971d363cac0878035224607fc4558f311e521a94839889b0fc20bd43b884691e4e014487940978682020c077823d016a02dc070845b03ea45243c187a30fae061c087803500e204bc04b8193035a18dc3de829b07d6018c2258f1f07961d8a0c9d0b9200d)) (q (ReplayFast.packedGroup 6 0x104c0c483f91dda38147288f0107c22074105803300d6204c4498783078616542cb823d0ed9370e3a988cf12b6104c0c490a69b33048c6cc84649b73208c1fc4d998ea6366446789970826295a6ccc7530712362446d858f0b62218c45283e10822231c1b288ca9b131d4c2098d798312206a699c99908ca0f8448a837314bb29743618a5499ef191c33c4c758b0e14da58bc16508c22c5c0a18a72962f033c011816314ce2a3c0b281230036288c3a98b17119e265c4c784130312163c45287c910e606f42fe820d0c6619e44ce4b17950a1d4c20983df14ae2752547ca8f13312c3601180130e821cfc0a54a8f87be276a542c3df11a5299e04480850b4218621f8c3dd1325083e019806d219a227200dca2314ce2a3c5428a8f0046033c5338163203e288c3a980d301a2006c04180850896088c10781d303ae048c09d862307e2265c4ad89990b1e103c52443f18ea60224043838907ba25b44b589710b1e16c442d88630ef60fc434086e713050fc63a98089010e021426f8f791e1e0fc44524a85950a2a5e1118460951f020c042875d03ae05940ec4a858112021c0428a730e8204ec1d7875f0e7218bc31186e7151e0f7c4e989db150a27ba547c089010e02144ca8999134a2a1626f8f791f2e0fcc7874a8181060214314822503ad29ce539898f07c6256a539c3df07ba2582533c083010a05a40b681d294af163c524d023116d28e637f85ae9447270436389ae9413272c36189c093d30f8448049c39d1e06e472549a3835e06c471a497d8686091c1444951a1c6414c826492185724442475c33f047e0ae414448c580a202b245dcb45167e124459848a985a60d4a126c24d049e1cf244dc73d049e102a44acfb30c6a21b443d8660905f140428388278c421df2412c13f0765207e0fd84010345205608281f501bd201e08281f701bd201619e82ed06f6200e37586e08feb0cf418687f384820baa3f8c6c70d8633da3f7c6bb0d7e1adc67947e98b420f2a3f3c6850d351f8e3eb80df010a102a3f0c6e90dda13fa3eec82f0fe91c0e36987028faf021c1a280de8fab40042f387d18dda1b8a2c2c62303b114ae29580ad0de616123e6c057005d0b5611d82fd05a910b6347874b0e7909fe199823d078209fc894842c8f8f152c34f84b28f8703740668289002e01da3dec1f90236058a3ddc5d10f73156426147738aaa1dca3d9c1fb08020d14225431d863a1ec607d80ac8f5b10c41cb84048f5718bc05381da8f53160c33d47a38f461b343618b088f472c343648bfc8f3f1e7c23247a1884242da252c2310c4a12923cfcf1f0cfd1e7602380768f330ef476647978b1a16c23cac13b075d115631684548f1f050c1d747878c4a16ea3bec5a10c291de680c85b08eef1d5c41183fa8eeb1bac3af477388f212fa252c67f0cf2119478f84608937126c00c84a48e0f03f4056449d8a4211cc24e46ff90c6229237ec84f0a291b6630f859b0b791af612883b28d130e4420546738e4216ba338c59b0b8110a603d807f085119ae1c883b08c9b0e441d7463f9162222436c463d82be1d342f44639871e14ba31bc74d07a5180e1b987148bbb3ef418445b9914616ae44686da8b2316642de4561871e0ec22aec8890fed14be3a6815f07a514b63a0875e898b0b9420544a984561182245c62109ea184a244c62307950fd643d865e8797067430a43a184d6163c811886e86af0dcc23243518f961d5a159c26309590a5644488b0833f0d5c4398351033e2a043a788a4833f0a541a8819f14ce0acc52b861d0c860d5c43a882300fa01fc1e583f50ed21854210876307f61cc44e184010dc50a561ab8871111a0a521acc7330c250d461ab8871111a0d4414ac29507950d460cf8a670566295c30e835710e222341a8835885670acc1e542ff86ba4402159c2b306ae21c444682950ea20bfc21582ff06ae21c4446829507421d9217fc19f14ce1924325835710e2223414a87bf118a01e403d807f0c52199c4758717069240344f4841905fe1d941a080df06de0c1c4a842b386ae21bc0cf8a670912189c3128a231472163c159448986ae21c44468295090f1d8c215c7290ebd0fd61ab8871111a0a541dbc72d0ebd0d5e0cf8a6707ea0fb40cf8a6707ea01f40408487147209ac52b876908421224475819f14ce0fd41ab807d00fe18540ce89c30ec61ca41db842b07f512260cf8a6706ae0fd41e584a9076e122424544a9833e299c1fa848d8e521d8a245c19f14ce0d5c3af4487833e299c1fa873f076e121c3b142198452086406f43b78796067c53383f506ae1d7c1db86f314ae254430a8411083e270c0ce88ea890f1cd439f83cb033e299c1fa8357090e23ac3af848980fa020403d86f1052a288c448888f0f96214428a81bf0ab6081c33d44878e7e01ec03f875f0de60a54539895111221ffc184825104ae25f40a383b088ab04f42de442b833e299c1ab83cb103e223414a875e88530d3418343ff8f7e207a1fac07d010218cc321864714ae29242c9860287db1ccc3b143d790a60f3e3ff830887972a143618a72876f067c533835700fa020413585ff0c0228e4319858b0b2629243a285eb0bbe19dc7ec85ba86af01f4040861d0c4a0d5a1bcc36d08c90d5e52b826b14710c7e17286e2833f0c7c03e8081033e2a041ab83790ebe1d0439f872f12fa) (ReplayFast.packedGroup 6 0x21c3ab8823125a1b0c35b8dcd124a2a2c701c37308ca081c3328dfd8ab61c626e6c93d0112021c5438dcb8d1a1ba249ec6eb102124b61c4841105a60ccc1fe83bd1c7a3b440d881b51d8a05cc744467388221d4c452439d925a0e744a08dcb11960f744948753082619cc49e8dcd129e229443185af092624e2339c8a5116e218c4428dfd02460ecc128894f092a19cc34d4dfd8b6a12544a74dfb8c3a2a126e6c089010a162c2c78209128d372e041808507ba24a4111813b03a50e76496801b1b96020c042839d119604f40ec439d9152251c0c48dcb1b9a21d46fd894b0be208c41ce83dd028624a26fdc8a9128e3f844a183dd0b3217b449481430b79373645489470312104c1c480d3019e021441183f91b9a17c42f6894b1286196431a83bd1d85373604283bd1d81372e454894707121d4c31686251196252c20981890eae22c4411886b07f23f84210812f12852c363788b0c9b8f128429c4dc38106021c1b6842694e7020c0428a729b3318942f585909247366448e86b71245366636086c914e936263ab87cb038135e646b8189143534ce1698596961b022404185770a6d2a1604480850c86185a105c08704162a140d881b51d2d2a161058083010e38cc0d78e54931f263c4774a738c5208ac0eb4a5788221d4c4b68a5712e1288e26f85fa9387163c2d849a38b62163c4cc48a98112021430f88a8924f403c2d848c18d0a0b4c26f86da9153166c30c481b806601aa40cc6330ecd165e3a9878107f916560418013010e00943af8325064e0d940f144278de60c92105c083010e02147248ee703723a3200dc0cf0046058c105801a847b1ce4358420b884204ba01dc8f30d96235200dc23d0036288c01180cf02c600ec10588cf0eba020c04383c311960c941b283e1118d0f0e46783890ea603440448087004a021420883330eae23bc41186e70d1a0fe4340828f1f86000c30d85f911c10cce3a984111151082e01d823d0eba006c51187530046033c0b184130c360f0c0b2816702d21194105881106e60db421381890666269440d892c86670624209838907f2207442f83330b2a050c1f0890e884f1d4c4cc8a5b128e0e24454420b8c36411c52e84130ea6062410581430eae208c1fc8389070e256a105c189089a020c0118013010a052c1cf8597133a3bb47028e51041600cc21343c3819e008c0b18a23047a00ec30d875d0786206449384130ea60224043875711522304411873907f21b9c4c7c18914b5249e1e1861b08261d4c3ab882307f206244cc894706ca0f8448a48198046033c1e181630c361d74044808710321b9c39c88c188261d4c3ab882307f206244cc83dd075e25c240cc0830eba021c19284130ea620644cc892d134a062440dc2d30eed20662098753071220646bc89469033104c3a98d790ea622a452d461b8112021430d48118112021c372478b8d921b0c49345d98ea622a213bc263064d00ee51180cf01a2112c01d801b119e29cc20987530046058c0628089114a1d5c41185d904ee0ebc11a838302560fe40c48a8e8bb321cc4318a23047a033c068844b0076006c467898f14e6008c0b1808901060214091816502d2050c4cb878b0256189c54789950312163c13585d91c951e2e4ce820d1e4900ee00d8a85019e0344225823d0036288c01181630112021401d8a8f0c371684327861a84ef020c04288190f1500ee20983890046033c0b18089010602140c48e4b1e0a0fe440e885f07be29cc13b85ef0c4a189c01d89d513a6048c2c785d98a1e16ca13bc083010a392c06780c5046a3ba40dc8e8f02d2050c2ca89d4847b033c0118163047a09dc068844b0bb2174c3b342778046033c11e81630ba617640b4801b144609dc46784259a6610843b34277944608f40b483c304ee05b43a9841303121184210881a87870e0c1c48387075e256a199c3dd07c223ea13bc023019e058c533825993f61b1c52a423d819e008c0b18a670036288c3a9814d047a0ccc4cc88e10712104c547825908420f84212891502d6116c3bf8811078609dc164442587ba0f840c18971122a0ecc15f846484b3033c011816314ce266421288c104b20e72460c083010e0fcc73781b51d49109604184251d5606d473d481993463a640da8e56884b02147834333819e008c0b1823d0036288c0688425089600ec06180cf018a08d4586403b950a021c0428189073a3c04783816b066600ea3c5c9c31dd1109622680cf0046058c11e85910036288c0418085118205ac6c48189084a265c7498e511c0a04a409380e3084f109c1f4806b10321e2a213c0d1004a021414882a1050e3bd2212cd89071206242098753103609660b584250077109c0448083010a3a4c7878e511c0a0f8401d805901c601ac3c182591e2936260438085119e34cc21083dd07c20eec46688c70766117c15c8ef507e63d3a699c3890ea60f741f088cd118e1d041d9875f04c623a44658411115223bc58bc6c30dd623ca460c23d0036288c4608b0d919e06241cec083010a0e7474948c1a162060c2cb83dd119a0ecc409cfdf08c9165e1c48d888b2b020c042858f0b620e7677681b91ca108f6067802302c6299c00d8a230ea60534068808300f2021c012808502ca059c5868b170842112c3a28cf71a6636642cc8143073a1cf43408dc307120f7446088cd12ea))) (q (q (ReplayFast.packedGroup 6 0x133470e4e2d85a6108a715c4d71f3d38a6379875e865b0a4c1964e278042004439f84a09c4313647d54e1d8992387270dc7370e62179270ac7411f951ace35987310d5d381e27a86e09c0b1bd4053853a9a671d0c6994e038de21bac2804dcd8a12128a6e3c6210a5936e601080110941366606b80c70b0e1bc42c04d798c4606740ea4d3380ce01943594b17a04216ba586c06500c60e3c1ea4ae980ca018c21c834a950b078c193432d865a2ba2538c62303b509ee11c833904f5295e887885694a31a343554a2b8e8e1d92306c60d207509261248286815302a47e580ac885f0cec2174a098b4627a6240873c9397188427681a6939315e433d45eb83ae074408b903a8b3317ac6cc8cf702ca166236ac8a3111a1b524e2c82110e617f24d4c2011fd1268e0318061046205ea4cec6850d0e33f24c7c7430ec5256e314867a925b1d1c21c87669187168430987730bd122b60fa87d68b5b1c842d6869a8f03107c3c048118eba1e6e0eb81d5009a02b23c0c0930a33228c42785188ee31be434386d48e171bd405383248df717c436c46d780a202c2336c089010e1c2a1c5c0031316020c043838b12ba19b419083650dad19b61c5866d00051b5e1ed89008cdb25746e189cb0106004c043802504e20d9419286f50dde11944d889c9040e088c118874f11a226ec20e865b8ad2165e3bf887b0cc90e2e0018dc31396151c1c589008a8f020c043836504c60c821c5c6c51381000e0018a090006262c1c589e889bb1d3c49e89c887170dcc00180d3018a119426e89c507161d0c30187630de2138e336858089bb1adc4e0439d82e211921c6c7430ec90e2e1b98718865f188c0eb42d188420cca047c089010a188c30b408d811a390c2858e3e811b14342878eda80f3123c4b3403b8dfe1e5a001c01b073a00ec32d8003119e267419780791bf6266203cc997118610443a9808300f2021c04281890b1e1d5c45887cb10d6222413585fd011a265404984dd1c9238ec0e081bf05a2049c092915f115902362a38189118610440418079010e02142708627135223744d282d309c6392475e8597011a023c0f78723071a0e2c36b87710df61e6a270c62716190cbe45489990312189439f88c308221d4c044808300f2021c04287570f961ffc411878112b61d7c408892d134a0b4c72483fd1dfa3af41fd8305011a023c1c6838b09c2138c19781ed20b924b637589a10d8626a2408c189082209441d683b30706048c2cb82fd03811e0620887530eae203c1c385f1046205f409189a104ae0ea2001c39d0076006c32d80030f0220422ccc5990c8e1d142f1478191520f744968a510f0225c2496c38908221d4c0418013010a06243ab85971046268c1fc82fd08420eec1de845f1d76248475c4811803623941ee88cd0f0317c4118814302f919ce1b9824a80070e7401d801b0cb6000c33988110106021c3c04811873a00ec32d80030ce624b453683dd12ea1d0440887ed143920463a98a33082229b453188a510a2024c24a88110a321bac538856713fd24b61ce803b0036196c001867308221d4c0418085125a28ac51380930eae208c4d18a85131d28ae5868a8b0d8629e2496c39d0076196c001867311ba2044375892d14561b0c510492d88221d4c3ab88230036020c042809313460624542892c942f08c423049a3871238ec1de83f8925b373452a48dd8112020c0138013125919ce0448083004e004c47288db0ce6235c46e88ef125b1bb46e348dd871210443a98a8511c2163c7e1868511d119ce1c484110ce623bc1998421150a23842c78fc90c661da2339c8e907ba23343a08b170ebd000e1c4801b073a00ec32d8089010e19cc30e862700060b4c49688e111ae137c46e8ece925b0e2416984110ea60ccc3ab859708421ffc7018d7880070e7401d801b0cb619cc313861d0eba0e242088753010602144d18003127a24b24d1c089010e236c47088ef0b1e268a001c38908221d4c0418085000624b6513898f012638ec3ab83bd1b71000e06880890106021c01280850dce1a04346828f0006285c0498fc3125a17e452e4a17942e3f0c2c78a1a925b38ec1df8e468ce71d741c484110ea6022404388e5146619cc3108a510b1e06244968a6d13471b9c3408fc2925b0e242088d328ce723941c4801b0106021c50e80930ce629b41698e3d11bb0ef41994673927a298c3618a708cb729cc4ce8e0714ad109624a83c3913e218c2d7403b873a020c042892d0076381449688e90d8e235201dc9a314ae268c46d867310c6220401d83c3040e119447483e1118e1b0c1b988f28787022404286610c66185c470858f0c6a16c446e81230e8a109201dc6731102218c3ae83c30c42235c1f088c70076081c332855b0ad223cc1b9871a8077231c232837300750f0e3ae88db0cb6022404188e10c62163c2d784850a6a156c332865f040e18d423088dd08420f0a52bc083010a088c0eb81d30c46048c09d83dd14ad268e2088753010602144678e07132e2294431822303ae074c31181231345381e04180851c0b18b411181d69b9b1b0c35b8dcc829f053c3b44e0388be024c1a48306925b0e743398881125a268436486c311fe380c4d4492d8036022404180871c0a1e0453c893d14fe1aec6e58a748f0310443a98781125938161f08673110210443a9801b0106) (ReplayFast.packedGroup 6 0x10a4464425d8fee238c46f83ff127623b44dc875114b2190c12e49b991be24ec3ae807d010201ec3ab88a30f96213c0df82db0a2a081c4da855b109a19fa3fbc8df07fe18cc49d807d010201ec3fb86ef1372271c45188b1109e21ac18885170bfe26d4242849514b2213475a8a3c938f1bbc03e807b00fe1d443a98a59138e06746c283171a811fde47188df07fe24ec3fb895308521ff43df88511d8a26ce18888d88fef238c46f83ff0c6624ec03e808100f61fdc21489df1366228c458884f10d60c4428b85ff136a121424a8945127e17c475a49b38ea21d4c4d58945033a29aa3fbc8df0c6624ec03e80810fee1ff443588510bfe0c444da86430d86294a4d5c07d010201fc6c586dd1b09238e46f83ff0c6624ec03e808113da1bbc4f287f70ffa21ac42885ff0622276446cc64313690ffe20a89fd0dde27b2114c96511b2238c11483ff082a103c4d543ff91c608a446f807d00fe26cc4f689ab0dde0e1c4f283ff07f926ce46f893b0eba020403d89cf062214544da855b0cee213437789b2939f214c42787ff1d7926ce46f893b0eba020403d83110a2e14544da855b0cee17c43f089b3127e3b043df842891c724ec040807b11c614542b389ce91c7292c37788df148a214c3ff89e50852238c3b149e580f601fc4998a1f13c9292e46f8a45127623b44f68a4b04bb26d4188825d05b5292e49d875d00fa020403d884d0cee19e42ad82070a2a09740df484d91be24ec2f8884d147908a63ae82290e1f06741f6c3ed0c2908a646f893b0a12292c4da82290e1d27f620a841b1265273e1f189ce8fc312544fe470f91be292c4da893b0eba01f4040807b14b227b43a884151146229442788730a2a09ac2ad8a3d06fb17c433b42298eba1f842ad867b04521bbc384807b00fe1d8c3b487350e62110c1be8e6108163b1c739870f1cc9398603e808108021b74789870f1e051f86377807d010201ec3b1898f0ed21cd43988747033e110c3f084010dba1edc7278ef31e1a3c4c352870701fa3c2c00888110aa222b23f0c19f00f601fc374840b0faa3b1c7368e731cd2153c35287e11cc200b41474ec78dd21bbc3ae81c70cf6153c38380190fc1292e46f893b0622212c429886b0ffe292c3b14ec594b227b43a884151145292e03d807f0e8a292c37788e308360c1c184834d1d87095c4f24a4b8102292c7d98a5891b3259446f893b11b226d4188884f10a61ffc75c8ebd9d823af437789c69d831d4c20788a29d7b3af475fc40f083624ba75ec8a30ea629aa75dc73508093ae621b876894d701ec03f89bf143e24ba522c41d083623b437788c89483020403d80af1aa2228c514c41d0836232246cc9650eba23641188678943f095c18448d991be24ec2f888d9074e27f2426ca0d010201ec2b3848f0a2a213442f90050bde292a4fec08100f628142b3848f0a2a213442f90050bde29124efc9b912990e9e49d808100f6125428b884d109e221442f85b50b5e1c742d683a71145236649d875d00fa020403d807f147a1bbc49f8a350836095c18487fd0f92214428a855b0cf6081c11581bf11b126e63778a76936b24ec040807b00fe29ac377894914c2106c12b83090ffa214428b849113f924ae28a8567126d239e321894491c71d1c1ee892a91bf287c2078415083a1b44384893b0a1201f4040807b00fe1bdc51486db111e214443983110a2e14542ad856711be239c4da88e313be26e430084370b261d9c3a28a4091cf239c4f28a61149f08ac4ad48e38eba12544da88e31372293c5188e8d833a3a324dac75d0cf608c44e748df881e105420e807d010218cc2ff89810d8a3ae432188df136a10dc4ec4eb993be238c4dc8a4f086e067475bc76512271cd480148df8c86237c4ec891306ca42b2514c6870d0a067c4df89e5144b1d0c15149819302298250fc93b010201fc50f83370ee21b6c0cf8721131e18cc3a788a31f92213c52983110c86298250fc74f05291bf637e88a2930f3ef4183493b927601ec03f8a1f0dea1bc4376894d14fa29dc20d874f130e0c1c1a689e5052a1d3c03e808100fe1dc436d819f0e4622c43a190910eca0ff421b89be930f1d3c7de49818c86294a49dc07b00fe1b0c4c0893b0de21bb4544895711230cdc12b841b079e224249dc98100f601fc514893b0dd6095c20d8a250abb0c242ae833693031bcc37a8a2892ef0e5c1e84969840e0d242324965810201ec75b89870dd61bc44c0896912ee0cdc447885112ca145a75bc6c312ed259624889649d6b166c3c34eb3887228aa758c029002a09c2145c23f05153abe3a5823d07a93ab63f086e2825b00d409648b5857222d2755c80903053aa63a285a10c9e177a753c64f0ef9249e029814a8b9b163449385cc9d4b12543f345cd8b1a173274dc6250b7938867108ffe9d332f64665812915e938862688e209d2f1b2c3668b369d2712542498b2e8c1b1fbc677411f823e18320e6c0f703993a3e120826e9d1b166c30a4e8b8d2200ba744c4711f81162612385889d0b071442a4e83801e112a73dc6ed0d2613cc3704e638c5238a21e6c6b30d560f343a481629caf08fc1474e5185ca0c8a725c62b0b810cb62c785ae847308e41964e438cde1d7a71fc07b0102398a71dc4d709b23e7271bc6210a6d078e0338011003e078c6d54e3580ce01943a486b09c3b)) (q (ReplayFast.packedGroup 6 0x5b4737429d802e006417680dd0a010a664b280a5052616240df893b0a120a7406e850108f20a6214ec58912761424176802d0a02155414cc74f010201fc359852b033d07263ae87630ed21ccc2008614838f0bb419e8718825b094c214409d92ca029402181c9025a03f43ae80f90cf603dc07d80cb037e0b6c49d8509010201ec03f81c7013a0a647bd8f771e3a19744a4889114c10a6606581bf0b120bb41778241062e02f214ac07d010201fc4358889066e1b6c52982118e4218020e3c0b30002020403f86d70162005c02782ed1ef63cd47b78e0f1eee3c7412984d514ae22e2096c1bf05b624ec28480ad009a02bc462875d00fa0204096841b1d7e253412a8337128a223c439860104d6162c2e0893e825b1424056804f008a02bc0d6874f0166000405d807d010201ec03f812d1ef63bf479a8e0f038e094c78e806b0f121f4c108865d0df904b628480ad009a013c0228017015e16241768345067a04b4129855c825b06b403e80811de23cf47048e9f1e663d040e3829d025a3c6212ac19d0c2d07264b280a5008606fc49d85090eba0a6406680fd0a061404016801908e611fc30a8295052e02c40e485c112ca24ec28480b1079e3afc1398254852b1bcc04f88f1083a0a5214cc93b0a121d7414988c5015e02b400b8019009e0a64282850101ba153c17683cf1d7e09521e7c75d063b0674188c6150e76102a12ac93b0eba01f403f831104aa3bbc79d8f37038e19ec78b865d14c21254518425584aa28142478a3484ab095c2b3425384aa094c4a6431180fa020403d807f0a2e3be44258853033a42443ff82a914d50a4e16d81bf9276020403d807f037e106c14942a980fa01fc1954299803201343388504852f032c06682ed005a1402021c0a512ca24ec040807b00fe0c5c02181bf052729dc12b83090ffa214428b84911419010e4b280a5062e01ec03f874f063a010c14982510eae0f3c188429380fe020479a807b1cd624ec14a8509052e02c40268292852f020403f807d1dfa01ec73581c905270e947514043863a259405283d7062e0a54040807b0b12010c06582ed05de005c12080bd06ea03ec71f8e5d053210a205ec07d010201ec05e8e3f1c9e397473a84010526114c21480ed81fe0b1205ec93b0a1201f404080f701620a5c0e484010551010e4b2893b014a0c5c14a8589063a0f5c2848009017a020403d85ff1c7e198c73a84e304da090414882730092015c6fc8e7d1d0e03b435080428cc701f403d80811c9e07f42c48e3f067a3a1c17686a1003e093c0cf91030ab21aba271c07b0102397403e8e4f03fa38fc73a829308520b1403087190aa61f5c2718453810201ec73c8e751cb2118c2298ec3126517fe2c4893b0a1201f404080af015a005c022804f009a0bb41a2833d05520a5e7798ef1052e15761628428855306b4040807b00fe071c1548297058a246c47a855d0853246c12b88f4852f0a5c704829d1e790a5e14982971c250aa67998f531d423d4478d8e0b055204b218ec965014a24ec18b82950e9e1424059800b000202fc03e808100f601fc2ab85010a0600b400c8473090211e43078273085239247778ef91df602b4383831d01ee3bfc77b8e01098e0aa40378783107a12cc295c6870b7110a603e807b0b120bc417680cb068a02b42038e531c9a391c39a83ff8d4a1ad40cf43d792760c5c14a85090ded0e9e2ac8ffc852b1d3c3798a7d052a0cda18bc41b037e0c4649d808100f60b6c4a68337111e214428b8491126d0b6e49d808100f61bcc12eca7d066e223c114c8510a2e124450941bf95121bcc4a940a592ca24ec3ae807d010201fc46f82290c66097416d81bf0bfe2964188884f10fe0e9c20d8a45139e254c0ce8643136a15a4331820703ae0c5c04f80a51dfa3bfc2ab852a874f0c44427887f10a61f2c46f807d010218cc12e81bf0bfe29641d388ed11b221fc31988df1276142403e807b0ad2198c4518207138e1e1c6a0881101fa36321d3c8df127601f403d81c1024604a451e86fb0fed0c4646f807d010218cc12e81bf0bfe29644d9893a837f237c49d875d00fa020403d887110ea213c3e583110a2a26d42ad884d0cfe081c1158a45037e23b216dc22912ca24ec040807b00fe1bbc1d384290ea20f5c4a28a5305b6095c24a83090ff6145a1ebc96504520e9c21489ab0dde097446f893b0a12020403d807f0c1e1e1c6e28d5107fe02bc4e780f901f6100423142db874e1bbc03d807f128a294c516825707ae0b6a3fdc7ff10a51e1e46f893b033a190c4e7831113690e9e377825d0c66237c3ae807d0102103c20d8a45125e1e1c425886b0bfe25140ce83a7127e166c30c86dd086e10221d3c8df074e277a3fbc9b50fc315a432f478791be277c377893b010201ec28b82db0acf125449f44298ff60ffe3ae8965127608a412e807b0102145c46f8311136a14542ad856705b608c433f87e113ed0b6e040807b127614542ad8517090a237c18889b50dde1d7403e807f0be219fc2e1878703ee42a42cd8e851c9e1b74724425d91be24ec040807b07fe238c12e86ef05b61d5c45187ff109e10a449542db91be24ec1ff88e30fee097437782db136a1d74040807b0ea226ac4648517090a07f40c386431302069424a81170b8228b2464c8530ffe10a447342db8622214c3e587ff05b6) (q (ReplayFast.packedGroup 6 0x6940f8846281ab15cc38b40bb811213c427686210746029c408884b05ba214c0c2819b03321e8c05d80d5014e02243628875059a022426d824105e620ac1a28265062e22ba362c08901aa029c362833d22060bcc2bc86fa8d8b029c1668329048220ac13283170d8902ee04484f109da1884053884b10a6066c408889101760ca2457c76b0e8e1d0c44e841516320f84602489d85b6097463e86f918f11b166408c7b0d8a2c7a448c08909e213b431080a71096214c0cc82dd067a21fe74187688f47022427884ed0c42029c42587a310a521d6194833d220608644e4485383b2075c30a85a910a60ca412080531055214e06a8105042a440a3d1c8111096035405384ed03321da41a287d705e6090419483670f451bee00b86fa909b3aac0c040bb84820bcc41580cb01750b7642580d5014e188427684f10112213416e8227042e440c22f42dd81aa029c31087ab05ba075a426c0d5068a214c0fd821703ad035600f80d505e502ee02b858701750b760cd819910a60b7419e884d1055214e17980df04820dac1944835906a1162426c0530651204642686211021213604484ed1096029c0cc884d05e60d143b4484d803e090417f8328909718840ce88119f9e18521d1c3a3102120ae17980d5005d0d4e56a8753070e0d4a40acc030d862fea408c621076f0edc30a47fd870a224a3fdc3dd157d1fde1f18c9a8fd30b6c3f4874f0fe304a4524429987c60a623f4cae307be2b123f2cbc709bb1b0c5e643cb87be2ea215fc2bf18dd0e8e2768089079613741d187688fa71f4c20e841515c11f4e16d878787c632aa391c6bf1a251c361ee8c4a8dfb0f7462646fb894214ea2dcc74f0b711abe10685968ce3103c20e8ad4852f1d5c4518823111a0a5a331c2db07ca2d1232ec6c315f118fe1f28a908bff17fc20e841515b517fe5568419177d17ae20e82da837b08340de456787ba30622aec3df154514ae1b6845e89c7091c1a182f289bb032c06482f30052068a229c3dd187510be5e5842987be2eb21ffcbcd07be2eba1ebc3dd15850f2e310840104510f06207841d159d0e8e1a2881f03f6007406f433797ce2ab45d98be905261a1420985b8862f103c15f42db8e9e1a142dc42bf8ea60e8a154c40f083a1054565429f883a04a46c4429987ba307214bc6db0e461a141fe8bb6852b2edc2098ab485271d4c3a78bb88523257c1ef895884ff367c32e8df084f72c2c1f08bac84bb1d3c31f42559772104c55c425387be2e72114c75f0e521d9a0f6c6290bd507a63ac8a84839f07b413f41c7882640ca0dfc6ef1ca1067e2688e1c830f1344715412d8d6e1fc208fc341102903b607988b8817f00cc45740bd8c3e3a3205dc62f1c0902ce31388dc8163188c3f440af83ee07a2052c0e3113902760fe811e81031d4c26e407d808a4302037c1fd030d010e1a18b8080131bcc37586f10012010c06680af015a0f3c00c850480871bcc37586f10012140c28083cf003202c2004c297053a02b2000c0010dd6029453e8965127601ec040807f0dde255c20d8257061208a43fe4001814a25940df800100f6020412e893a8003027403e807b01020004727807f1cd6010c379800901ba0bbc20087688013010c04e800100f601fc0408e6b0de6162471f8965014a06fc49d875d0eb202cc00480bb017a01bc2ad88bf0a2a3a1c73a884b053e424444482950e1a0cdc12a841b055102f603d807f010239ac379858900fa393c06582ed05de005c12084011cba04b41ba8453044e27f405e40bb813a000403d80810de6259449d8509017601bc2ad8515109e290205dc07b013a01fc04080011cd61bcc2c4807d1c9e259406582ed05de09042008e5d025a0dd4076845280df01ec040806f1d021bcc03f8e6b12ca02ec72e8241038d02ee033807b00fe020473586f30b1238fc03e8e4f0176094c74387190d420cf4881827b05de07e40fd87e507d6390473c882b078210ba037c07b00fe020473586f30b12129c71f808100f6073c359819e80032594052893b0a120a4c00086f68017140c280859b08e61702000c965014a010c149809d127614243ae80b30016000403d807f017e0a6414882db0a9e15547368e731cd20c5c72d82bf1bee133c0378783107a1f1a18bc07b00fe39b403e8e491ce20e9471981c51caa19ec32e894904ae298216dc09d00fe01ec3ae89651276142402180a5052602fc14c80810a0614041e7802d003211cc23c8ebf04e6399c7348e5b05b6156c28a884b0d324244154c2a9137d0b6e03d807f05b639b214cc07d00f6162414c80dd0aaa0bb4177802d049e14140ce86151c8e394c726873307fd0a662818501005a11fc1e582f0817f259405282931452259405281bf0e9e24ec040807b053202fc2ad86fc817f259404e80a500860a4c148807b00fe39c449d85091cda0c5c00c85010aaa39a405f8df70092011c72d83a51c650c5e04e807b00fe39b44b280a500860a4c148807d1c9239c449d85090eba0c5c06d85551cd202fc6fb82bf1cb60e94719811702ea06940a5861109ee127c2dd42bf84da0afc38c40bf8166000426780bf00dd0c5e03d807f1cda2594280802d08e611e41398e671cd2396c16dc4c7140a095c49b429180f601fc148825304da396a05fc0b3001602fc03d807f0f061e3441e8859096222e42e38e551c7a) (ReplayFast.packedGroup 6 0x1ae45ee49cf84220fac26d8091938e107c47a8091065527261ef8bc6938f2d441ef8b52937f0f7461c47f78e9e107445288510eae1ffc4e380930a2a156c3fb8257137e0c2a4e3c3e3192926fe1a487188e3f125445288b705b62144442851705fa3a9218ec623063916ce12b84950b66145c1d4884f0e3e228a4dcc47f13d126d612b83a90e4a16c24d9cb6b131a2d924d5c3e316f5263624a896493030f7c5a849658e9e229442889330a25024604882da85b3107c20c8b52812312543a788a5116e1b544288885066a145c7528093012208ec16a86c905b1255e0498308929b2214752493b8692156c38d47fb8e9625da2eec54f0e2516d604985dc8abb024c45288510a2d02ee05d821104520ede338835281770844114842f076e08a410880bb0aba1fec553455d876e02ec10883e30ab902ee1148211131e02ec44e894d12a61d3c20e88a510c604a449d85b51255254e5e386b717912536108898f07c60f7c5d486b71755252614186b0928b0f94593493f87c62fda49dc74f114a159c43185b10f2e162c31e8ca2926f1b1c5dd49338ab61c4a2dac4950b6924be1ee86b7183510be14c842e92570f74608491b87c22c0a47acbbd07be2e7a478c2cb039a0ca2476ce951d3a06c471c48e787c62b62471d0170b01237e2a7871691bb16a40d08614845310dc11487670c12244a46cc54f0a012036210845e8b67203440788630eae1c742d9463f8d6e18fa464c8c505b610ba462cbfb04f62fe245fc27b07c632ba37fc6ff0b6922e62b28596915f1254802489f8d8e2f7244ec4790aaa14021dbc623033a0eda05dc62101760c74291c0bb10f2121c2918325064e0da47588895088a06943b187350815225675d876691230bfc38b48798c42121a36ac74f0d0a1b52408c0c9102121d63a2873c90a71b3c35f8b489097104c554482b8d861b1c5ef48218d861b1c57c48158a0e153c29d45bb811216ec2de8473222d20460d280cd0056141a3e9c7d3176210345dd47fd87ba3152089c1130cf11f4e20a840f18b11e8e646875587be30aa37cc29107c60f744c641ed845607b21fac86d07e91b16014903a8ce30f8c2ffc3dd1825159e1f1856687df0f7460a43cb87c6329a12ac02104a90f062d1802e84cb16d42d783a50b5902ee13280ba86a72efc19bc3df17410cae1e58bc6857f0b745e242a987be2e9214ac21501bd0a4e108842884cb18bc243425d8442075a12ac0d70a0d08462208352817702ec16684db04ca084412a825d078210742078ad105261a1456942938b1e103c20e82a90eaa1b6c445892d0ffa2af212ec25d04aa1d5416684db066e0a542c786850db6223c446887304d60a4c55283ef10710a4e26d825d059a095414a86850db6223c439826b1116217c2c78413036e16cc2498bb084bb2ed42098ab084ab19c412a42118176099414987a3057e0cac2719001059a136c16d874f0bfe084412e85b90df21a04362889d03122bea2ffcd0715fa1f4c63e432b89c6400416684db05b6344412e85b90df21a043628d0c857f099414985ff057e0caa1a9c7470ed50cae166835308421da215fc2cd09b620440c4832b104221cc13582be90231d4463787e98b1e1fc22ffc0bb052617fc49683dd18911f4e0c4826b202a0caa3d1c769068a0bcc016850701b615cc1bf8e828527099405d8292842322c42dc886b04211b163a186b48cc70e0c1e84293859a136c1498336852f1d2c1e84293852622c4435866305b60a5c5db8bf103122ad2331cbb917e62ae40c4826a8c7f2adc20c8bc88bff0f8c65443db87a6046e0fc811b03490e8e1ee8c1e8743041c2c3431787be2eaa16ec3df174d099613280bb05ba189c24342dd859a136c3b48437062e0b742ff83e30f450b7618b82dd0e9e1da42208437059a136c3b187450742107420a8abf15ba2b7c57183850b1a1a1444f88731f661f4a1d0c7e90e4216e218bc2dd0ed210dc16684db0ec61d143f283a315761b0c55a42dd8ed210dc2208299102909ee34385b884cb02ec26d826504f615cc24386270e2e0da416687630e8a1d1c16e829907c60f6a16ec3a1085e0c5c5538bc705ba06cc16d45a58b4a1cf22f5c58f04d6404c2d7431787460c5a2d5c057094109ee05d80890a0e008413d863f0b560bfa1edc5eb07b61a1416d86db083a223c56f8add10e63eca1edcb2907b6306231fc0bb04f6141c01082df0112406c06f85ab888a1d9c39a840687430e8431f85ab178622545e0463f95660e8c5e245ab87462ac444a8aae87432fcc5fb889517d90c5e1f38a8c84f702ec283802b0032052c239848108fe099480082cd09b606142018401034a03240fc81f10d8a0c3c1b4831704f60e8428d88bf00ee1ca42f485f302f50e86166853b0eb61cf42d583a10bfe198a1d0c5ab059a0f8c1d0863e8b571d1c1f18c1d07c22cb213dc473090211fc26d85ab0a761d6c39e87470e8a09ec16e83a3151a0f8455147a3993e0b6c64d45eb995617ac57043a1883a04a416d83a1194d1bee43588788d8b100438d85ab8a3608a21d1c41905b62fc45fa8beb041a225216ec2dd177d0c5e2bb820085bb2f0c5e3826b0d0a16ac438426585be02241b680d50a0e0084015847304ca0b7418b851b0e2d0c5e3af853b0e5e15ec3e7840685bb0db406a80890146148c06f875f086a1cbc20342658802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc75b483b8aae14023b6c3dd07c627dc60a44978eda20ec24b484f84460d5a2d7c6330ec5144e2c784df091e15942d78513109e21824fec633131d27de21b8a9693db163c2fe49e983aa076407c80ac93bf005c88944318f5a16243a384308163193c05849d9882e22da48dc9d907be246a4eccb0107ce2e6a4d9c3e307ca0f74588499d87c60f9459249778106022406280d318e9256e25e86b292a702140128384820f041c12a492f80c2019416443f59fc218d41fa491396ae105c5de48e7828e0eba46ecb5f082e2f2a204c085010e1022464c399073600ba462c0850106076245fc735054522564898810911f10dc23048518ea21d3c6544815902a14e2408c4370ecd1fee3a78c4518661fde458886b1f711f7631a83f51f6510c621889768dab10c454b463f87ba0f8c60b45dd830a180216ac39705a908a621887ad0e9a08a22e5c25d01bd16ee0c28517872e110420342398ea208e2252c397090f11043a382d487d70fac36186cb19e10fae68d86c719f107160e281a48527105420d8b7e807b3ae401e83eb05262f2a1f5c03d04220a6216cc361058109ae20d825704d5010639f804085ab08a4202403d807a000416c82d5131e08443b187690e6a10dc282847308fe00ac281832b07d6036c26d81a508160b3431f82da862f0c5c5e443858816101c1a282ec85b33ae416c437d883a106c54f42d9807a00041be82d50a06141423f847305b208443b18745131e0fac3a784db07c62b8456f8ae5157e2b74343838487d718b409e85c086fb00f426d81ad083a0df416a85030a0a036c01581a50ec61cd44d9840a86fb10740d6803d09b60b54281850501b600ac0d2898f0ec61cd420582cd117d0b66312837c85ab0004153c73f0de22c3a135c8b7101622141d487fb0d3500f675c803c838317c4252403d80020a9c00080bd04d600f41f182d515c500f62e5826b09b600043a7859b0c3e18540c280bd007a0f8c0e082d58d6e263c10887f68383325c5be88a501261f2442881c084d7000405e826b154e0f7c1088aa284d7172c00080bd0b36187c30a83eb05b209aa153c6f10c3e121a135c26b030a1d3c38484db0b7622dc45288850f9221444088517054e06f42ee81230daa0b6c2e0800b066a121429e86b70fce1c143ee82d48a2f2ef428b8b528b770df4280802d004200642f885ba86fb153c1be481196b62f8c28bc0930383145c0e087fb890a048c2e045dd97ca024c5ae45cb8de600041e5c61f20710dfe30f859b00ae014c2e040019d72000219bc6f306fd00060008337042217fc1f18336870b164c1dc433780022efc0008211066d000675c8001042210ba188c38508490b66378848684d70b6454c8417154d00f620a841d08362a6a000c03d00010956317903480030004283802d04d60c44378825501121da43b18443088a1cd439480df05da3f2c408840a807b00f413543118de20c4424343b98c6a3ecc437886911260ee42e5426b8422263c00084db0a06141406e8763005a1da439a843704d6177437982ed081606143a783cb07c624ba3fbc3dd18350f2e447841b114a21cc1e545dd80021774281426b8a0a00b428180dd0e9e136c4a987f705da271c20b88a510e6102c0c2826b17c209f45f847f78a9e148e3798712879709ac1e54515892a124c66044538d2e3f0a1ebc49514710f3e24985ae862318bc2914303844a256a14fc185059a102a11cc58f147107261ee8b6881e70a0c3fd40bb883609f2048c4171149000626d80bb0de61bc4000821103921da421b80f301220f5c55640f388a62fa2048c3530fee2d9c1ef8b768003263c1088769086e000414c89d8800302ec0e48769086e000404880f308361bc426d823911ce09f63a7871e839307241e742398422159a079c2110de60a72048c769086e1bc4108898f0de6136c4e3874f012223d438f841706062a9c13e82cd079d024655a8bc7079e105c16688c880130b3413e4001835a1d3c05d8211131e1bc400480010de61d7426d80910252107445288b710c6202c11c80f3133a16e41668895086e26d44ef4239883a084411c82db059a225421b829d87c621e211cc3dd16d502463a78211131e1bc43798239083e024438f82db059a23d421b8894812308441f588c5059a225421b809084731bcc1088eb9138d03ce049812908361d3c46e84db1146229414f87bf109e1f240c285150386185418881df01e611fc1668589053a140413d83070612052c29e82391c61223e1f18b7c86071254445888f110a214475283030a2d2796399876690f30f745b040bb90f202ea4e7c37308bd25263a589488c23184439e49b3859a0b6a1bac37501bd0976050825c931b1d340af85e292cb15dc33d4671a01a11922d9c37506c2037a114c58912ed02ee05d85b30452084433845b3845202ec1088352817702ec4d98229042216cc4b2898d158e0f64573498d89b608a44d983e315c62a6c56c841b131925964d9822909b62aac54c8ab9156a2a9c24a841712c926ce31184868b6708a410880bb139e26cc094841d09b6279464c8b7f0b6632c24f2c129083a136c4f289e907b22db42d9c0930b6527a61ec8c3693cb0f6462949b38176273c114821109b626ca4efcc3507b2325a4d9c74f025210743ab88a5101e218c1ee89b3136a159a4e7c229131e273c4eccbfb17fe) (ReplayFast.packedGroup 6 0xe0c0e48dbb05220a741f1874f0d0a0a7447a849505522d642c783c28553105c38f82a8853b0a744958878853b2f0c5de858f08490a46005873b092507260048397072207241f185ca839300241cb8391074500261ff8795094a0edc21784a50f2a10c40e4895306560aa40048317053a0a4400543ef87c62e72195c4a5086207244a983ef0012002c1fa829191ea0a4419543b7894a0eda195cdbb0de21ca415b832a876f1e541db457988820e321bac98f071a0dd4221829a86eb263c1c686490e32110c1ba43ff8f2a1b0c2bc83e3094a0ffa2bccbcd07ba129460f456784ba0eb2290c647131d124e3218488890f28c44584431888a065c20342dd892a0b72195c5770ec6192406f80a113510c46324876885bb124c65c42d58c921d8a15fc22b111d0ade2218764853f15e42b880de8393002c05ec6290c861c3a005c00b017a072400580bd05ba2fd41ee8c4b08621e1a0e4c391072e1c345fa40bd817a22fc0e440bd83921b54048901f05ba02440e480bd00160a7c15b82d518810a7e62383dd17e107260e4800b072e0e4414cc5670655072625281c90016159a0e4c48700160b74195400b83921cd41518299001607241cb863e853307241c8800b072e1cd415182be80170724005829f072e1cd41518298853f002c0e48391072e2eb439a83df05462f2a149c3731019002e2dd81c90e6a0a8c048862d0d0a1d3c0e4839707061cec005826b0539002e0e483970722271c048800b03920e5c1c883110551002e0e4873b033a188c04884890c32194409e862d0b820764290800a83931f9414981c911ce10c437e41c98122407c149809111ce02f43f284310392106c1ee8c3f188a164c3618c4f054e30cc3fd84df053d1fde3a787f691cf1f9414984a50c7d23763a4873d10a31a3c74547e593ee024414988e7094a0afa3b6c4990b810ee6016826e85bb239c0484293852627dc1ee83e30d8e1294607429393ee0a4a15bd003086e061415b429385ba1d443ca83b911ba2f2c45288730122407c1ef8bad05262fb21dcc3b90b77407c04843b9894a0b743ca8091138e0c4639f831117362e8c20b86350b263f2436188f51b760ffa188c73f0d0a1d441ef8bc10b260ee426f88f51b761f9216ec9f7094a02443ca80bd05510ad63199028852716ec7f040bd833a101c39f859b017a1d8444d425d84be099c01742298e9a40da05dc5a3085902460488229148a2fd405d83dd0862312a114c091017628340c2819d032e08a4149825d086202ea12ec2dd0e8a20443198437056a097216ec43705ba311c15b8c4085bb10dc12e82b705ab0f745f5425d8eda2fc2114c091017628340ce8913030a2e54681825d17ce106c45288731fc2340411489be84bb0b7405dc091148a02ec25283df07c62ea205dcbc707ba129460c409184ba024421b812e812302ec522809113562d6a048c0bb148a0b5412e80b10e8a0c44428893f07c62fbc2c78091057d214605d8a45062211041f182be8123145c0c2809110e620642fe40bb84ba291405d812f086e110414e89c68b971b0c1ff40bb8176172a15ac2b513d902ee16a825d148a02c421b8441055202ec18bc3e3082e08e42498252817710dc22083f505aa09740588a45086e1104154885107fe02ec220843712c2257c37886b709ba0c5a428c7090fc90aa61f783e305510fbe1f78bc28b9704bc12e44dd931e1c5478f8712885321ac4f643818caa1d8a16ac25d0e8a291415183810e8a0b541db438188820eda12ec9f704b90b765068197033a0a4a12eca4504ba0c441f184a5148a097416e8311978a1adc656838d08820fd212ec31107c629141a98311094a10a44c08381082e02441ef887312b22e945d186c30e3e3f847d983ff11ea061426d825c87030f8c0ce85170852067428b874f1302067428b841707be2e8c361858d07fe28e42e5849511e90c461888353148a13742ff838107eb0f743638c0e870321444af8bcb17362f045e186850b1a0ee426d84df177a18bc3788381030a09721c0c63507ea294c1c0425d9b761cbc378862f0816101c1c28445002e00b412e87d70ae6128429844dd894a0e8a188c19d0a2e0d4c52284dd0b9624dc4958b7916fe2d845ba858d0e9e1a14188492b84ae106c4958299129b1d3c4a644dd833a145c1d1c4dd0d860e8a2ffc4411455172e6dd872f0b950d4e52285ff094a0f8c1a945cb833a172a2ffcbbf0d6e32741c684410bfd298624a84931985296624a849319751c7e3a7871e853f0a7c16d471f89be1c7a52bc053222128a6242869a9137226c1c249138ea21d3c68745cb8c5e244c4a983850816101c00f8345088a172a489c65109da185a1ecc5570cb10e0651489ec852710dc1c040bb81760a4c28a8239082a2372149c2930a26124c489823885272184149849504710a4e61083d9179d02ee05d8bcb0a2a0a4c11c40bb94ae02ec6418b750926106c11c494d929a22da430c415082e2d5205dc51309be02ec5b945eb8b1a321a004c4df092a0cb42f58861030a2234004840a922710544894a579776144c5de40918e9e0242529c4852079292e06d858087030e0452582ed04821faa525c0dd029d21d62d18874948b0e443ca4a418aae140a51ec8b7145b217c51685b0946b3f144f64a3190d617f2516c123075d28a6437885f0659284e2108a96941b)) (q (ReplayFast.packedGroup 6 0x1cd411e4ba788122dea5d2c2830d621ce41e84689810e02143444ba38e862942514c58b0e4228a45884ba184c616ea5cfc6f51f9513b627686410c2506fe17281bf064e03ec055432384c60c8a5cdc64f095d2e563f5864d00a62d4a5c9c41f0efd2e060968cb296ff07d439587291c6a2dfc5af80de96ff1cac39483470d592dee6e1800296f308c42f943a387462fe435d8bfc8bcb1d042f2898d97b2205635b8bda8bcb1d0436386bf17f10a565b0876284431ca43a0872f076e40dc0328815044207dc3a083b7046a057c07f817e84431d6c394872f0e821cb4462822304420edc0af852f206e26342f283470ab20a525bbc741076d09b63a0804904e20904136875900fa3f7c1924b75866e002a5b6c51f01fa153c2c14b69845619e25b3c5270935299e3948764902b1cb4323898c8dcf0f8c5e945818eb61cac39f8759010e004c0138083011203140698a670dce128440a858096cb1cfc8734b618eb2154c389436186c21c525afc4bb0d550a5614a80df03fa2c3a0fbc7290e5a07dc0f985e296b7088c0c1417b8e521cb40ae85e303ee05ea5accb0502522a4a5abc38705a60ff25a9c2e505d209ba44ac1f703e222525a8c68d0dc5080e1018658969f0d1c1244b498872072a59ec43708bd03ce22080f2860b10441824b1f894e2c7a1aac01706a92cb63a286570ecd0bf60fe82fc964f1d0c3564b258eba0c9207bc04501ed2c7e802858d2021288e2c98a228c2318442054b198d1a2a9a383c51f009a1c1a588c62d0b8100162bb8004961f1d6c0ea42c385060b0a586c9f70ecd06be0d78d81037234fa0d7c1b5035e350a585cb0b161a2d3435d8b48961b1adc3618b4e96171b0436486cd1a312c1e013849e88ef11dc24f424d849a3f42581c0c901b6160a572c01515c92c061c483f895cf0f2422e4ae58056127a080c10108c90d0e1238343050d2b862aa847922692b7e136911115bb0e3c02983ae95b7042415e807695b313d41044ad58c3a190c30a4ad182be0602567c6350cc12b2e29f856a958f1bf40178133075d2b0e34784b90d6124de3a38ac28c6f0e3c49b863695870e3c8158439207e0f4a55fcb930d8e2e0a55ec14720552ae612884ac89031cdc30a8619090220ea55bc55709fd2ac639d87350bc510b63a0842c955f0a0c3a589f18d1a1ab246fc8df0dc1269e2bd909a930b1edc16146d58c9e1b524acc1f10345254e01a810f035e03ac0c7895300d9093e17782eb049e1b82481c68504d500464ac83e307ba0f944c289cd00221b2c4f8401192b20f741f2898507c6240c03280610022007c16382c913370da4139498580ca018457488fd13221b2c4cd89a692b3258c557895900ca018437c83e111f20b241b986cb13092abe4b1897b8d7e2adc4bd481988422062537c68d063d0be639a8733033a0be42444a6583123f8252fce29001527761c3840f07f1266e1b982c892e7019c03187391c3605cc1d74917933625cc55e8a6515622abc48b806500c2297c16483df13ba0dcc3618a6e93370f7455c899a957b1adc52f4abb8e8e2c3255cc3e315d2277255bc06700ca018c7574ab38de60db438a4ab193361d2c5864aaf955e0f84574899a863f1bbc18f4aaf87ce2772556d09300d92aae8158270837b10640de4aa78dd61b8a0c6c0a703190d4e31183528337188c0cd45998c4a166229ac33b208914ce29a875d0a652a9626a803900d92a8e024902695371d4c20686fe86b70dac1ad80de937f18744df40f580aa03d254cc6b30d5a1a3c25e4a918bde33da544c4dd07192a16091817894fb058c1ca83ae94ef1bc438d4a6b846627da529c5f11d35292e13187ea94631d944fbc43d0876037a4e3c23308c526fe321867a9367083433049ab8dc6010c35a433d867a0dea4d4c083011214e210ac085011218620c3c187042a387a4c0c74b05061ab207bc0f70159257e1158356889f113c7c084571e49254e8308784928b1d2c358493f844e119206bc5810e31031e06380d70b0124de11f8228885b0e3c216430585a60c122d2c7490b490bee17d8f708d8b0214043840a86031b1417542fb9f0a0bec73f41518112054217ec203080d0bde17b8f6b1cee0bf479f42f7926e0bdc1808e6e926f397c17d8f3892571ccc35643f58d660a743ef419b83360fd248dc29d12b50cf619e86e292270cf417548f585a60fda473c0c9149522fe06c90d090f307ec81d415188e600ba086c10d02a120361b683288ff711fc27f47e78e760eba31bc15f045218dc1a382888fcb40ec0ea443f85a60c2210ac4c91c4908160cc8614832f065c21f821502b608123e7cb2307c62c123c3c4710df91c7e1c383328e1f2d541f18b728e1b04dc01746fd87260e5401746d58b42129231fc5530b0110be2b28664884b10bc21245cb82be0d2a2ddc13b076513ae31e85f2889f113c2288f20852b088414a418d8c5e0632252c6230c2510be1f18944884b2c1c1f38bc487ff027c0eb43f58b5218521dbc9b312350cae21987ce84033fa410084eb1fd50a763a486ac80130a740058009094a18a480f813d044a0cac3de81d487471adc3618c0086a7067430c432b827a05f218bcff10fcd0aa633b867f0c92086214ec00b0be20022148c5750afa1f8a0e4c6c70d921b0c59e400980160afc0048391072e10bc1a986850e9e00241cb83910e5e) (ReplayFast.packedGroup 6 0x9dc4a784110ea20e3c81888e9031224f43a38a7907a20b4c21087768123024414185b08123279c040c3df134101e610580790d12020c043809113ae070c379827717d20c9c4858251010229b420689b711a2188c09d88c48103021c4918b19010222dc44283e7123a243c7528924838701e434489d70102024406780c504b20aac10481c306920bdc55f89351262232c184877f046a252c418820d0d5e11645e0850d07e50bde062825900f2024434489d701020aac10481c30692033c18289d311a60bdc049823511ee261a182c689010222c445190910f7e24f4197830501260c1a182c68911a223bc1ef83051572233a197c689144e26c45f08305084609442568994860f1a24040893d11461efc1858251060e1a2425683df134a0b4c4c542ab827640c42c28a8e8387096415582f70612070c6fd88e0861337ec4a342f79bf6276a0e1c9d7055624f46fd89d700f21a2404088a50f92228c3df88b1212202444db8a1b01260bdc0e181231756108c184899904a2158217bc0790d12275c0418087127a2eac22b8e64855701e412c8083010e0cbc12882ab11a6232c1ef82f7119e23542b088c702ea0b2a155c9d7012201e4344808104b21dfc43d80cf018a08d4041808706a20aac50e89e114c626ec04982d31cca115c72a42ab80f202444eb82590d1202043bf887b065e09441a880cf018a08d40418087085e08344e98bed11ee024c73282f7055605d41658904885f02046fe859686a32afc49a894b041a10bc49c432f8122275c49e832f12aa250455f894d129d0cbe03c809113ae096406780c5046a24f4344808111461efc1a8843f065e165c2ad871b0eba162c5178a1b14aa253452d458b8112021415a8616887f02444eb893d11ae236c477894d11d10d4650e8a6313762394049843e865f08344e988f712ad096603c8937178908263448a6d11a21044465409193ae082412c40798106008c009808500f202441a8814b065e162a366c3e312cd16c63668a070d7e29d22c5c09112fe29721a8c091115225c448a858a812301e4011801301220d440a5858b915229721a8c09104462f2c1f189f2812301e4103812306a20894111813d0b62162c104808f0c6624f4048871d12ba258238ec081144227ba2d8cbc91336109a2c5c8f312e10d4603c80230026052c105c8a904b101e6105825913ae37ec4f5858506a2186c03c435186a210745e64351919a107c4944079840e22a42c58dfb13ae27ac2c28779019e031411a835112da2fbc4c1896f12d61d3c2c6807914710d46454871d06a216c481483dd0c6624b44cb4351810e04a41a88a1907ba1e5c4ca88630f5a0204452471d8b6240a41ee8633125a233a2d8cbaf01010d46044812910ca1e5c2d889430e3a0d444c4486590ca218c42e87cb114a21ec0e18d690a1a19923bcc9751466290c50e88e5129616340948779131127be81483e313c127ae06780c51b8608d42c2c083010a16124ebc9d70d8e1b2c53f49d7942a1b0c50349b587ba26822c5c209010a022431086171152020c01380131f6a2f0a104c0850112188430b8633041216842c588a90106009c27086f11c6e3f044ea89b50d7e27e458b89fe93ab1cdc39986aa936b28ec58b8a689313106c04981290385082e1058a5d041625fe4b8891594aa1b2448a835711e70f8c4ed420b810602140e988f3041623a446686c9118e0d5c51f420b915223cc105897f025228dc364890f06ae0f8c4ea497f92f22fbc36486b7130623ec4bf874f136a0d5c4b0877f10f637ec4c7897511db18cc4d9420b97ba082c041808511e626245f789830da623b24dac41906ae25824c4c8f3131226d40438a791632248c1ab83e313d526d604386c7136a2c6450749b58d6e022404387db150526264548989146e1b1c4fc49898e9e107445288b710c6202c30d8797148e26d41f189431b86275a479c8a9010602140e989ef141623cc361897911d229e420e81290e9e2294431861b0f2e291a479c083010a074c4c48a8b11e61074094874f0c3600ec5264a3f87c6234a505ca3f0d8628da4f7cbbd141629fc35d8a7493d7021c4f58b1913dd2fbe0438b1912f21adc4bf48d58d9e23525f6c9ad11a623dc10549ada0562f1247bc689135a021c5f489eb11ee2c6416989ee97d709bc2564be99b8609dc48286c913cd23de4a789350d920d5c47b42778106021c379827693d7279c35b89ea97c7020c043827697c326c41698a2694db1a2420c841f082626b42a3893094c7021c5368b1914c61adc5344bdd8112020c04290fb17ba3bac0dc8e4e97bb0224041808521f63a425e6c41b11952f2e4c486c312f12886207841b1261242e51086c912152f2604180871815266e0098025133609c25e3ca070d922422543c9e70d8e27424f9c9e70d8627ca41ac40d1069282e35b86c3150d1b3636386b71415151e6e185470d992f16344878b80062efc6e186cd8f1624743668a7e978712842994b178112020c29b89a90ab6121458b495d92ba25b44b58979092a2a6a336c6ef0cd90fce0448087010a3c741f98eea9783020c04380851c8a0fcc72a4bbf8d12151c0014bbd8112021c6e54bb98e6a1ce43554bb585060b22213c083010e109a5d9c4d11c752ebe21b8408975b020c0098087004a09c41904bab936e0b4c52d40d181a2033c001844a847b))) (q (q (ReplayFast.packedGroup 6 0x1d041db83d3076a04c408b805b1d6200ac00a801d00460dbc37980ef01d6038c0558d731b0236447f38037055a3fe401f878900e102ae3ad873f023e07d40b982350aea19dc6a984a10aae14c4055406980b601a4397872d02b2055409081f102f105660bd835d003a008c17f8523003a008c394873f0e5a22ac88585750be605642f4417b80b601a41b4836d0e8205ec0bf405b86d200541b7807700b506c6394872f0e8207da0cbc7411bda09fc212417b82ae0eda0b0c1610d421a8c6f141619b7e1a7c6db405b86da0da401f805a80d7091c68f405b8e823ac4693801500561cfc2508d2d0d3232341f38b3680972d64598403f86d20dbc13b803f00b601ac6e98ddd09a234d4025807680d70db41b4803f00b62ddc39587290e5e1bcc355806b1b9e13446ea8d2d00fa05bc07283d480d7016c1b6836916ee1cfc1b7835d1c4e126c7ea85730aee01aa0afc73f064e02942d540e592fa23ac193406b813201ac69b40998e5e1cfc39685f309d6160478f852e80d71ca4397873f0e5a01e426880df1bbe056c2758f1f07a5016e3a0836906da148c1db8079036200fc395836906ba1bcc455805b061e0c6415580e50dc637046d48d2d1bb61f7c1588dd10da61b1c5a5405b86ba01e445581b1007e1cac394836906de1bcc17a805b1a5a2d947ec8e8902be015c02a86ad064e07940bd405b86ba01e445583b5007e016c7448d4b00d6299a02dc1dd076a06c401f827706d20dbc1ae82f50b8a058402d809902a501ae1ae8079115615440d8803f04ee0da41b782f5095607ec02d809900d63f9c6c3403f89ae00fa0a6c5510bae056c25e8027115500fe3a0836906da0edc264872b0e521cbc1b486f3007e34bc6ef826d00fa05bc35583d512fa0c9a01fc3b500f209dc395873f0e820da41ae86f3036234d469b88ab0aa205340ad803f0fbe17cc25e86e10cd20874016802b003202941798197150a052c690414d9a761cac18783191a521b8c6938699021a34c436986cf1695043628f889c81cb09dc0ee85c505560da403e8319061e0dbc1ae82f51b8236a4696807f0562376c6ea83350bae174402d8dd9013204342a68d65154205cc6ca40a5805a00640f4406b8066038c0ee80db0e7e126c2388b650a1212f402b8055014a17143c9810d2126358c158806a80b7033c39587291afa35ec6bb8fd916ca0aac356801700aa0a1c02d8d5c81333fe43c481b104ee1cfc072809906320aac6d48d771baa00dc158814d00d617cc075821d1b2905363a0836906da053411d825b876a0eda11dcff90f121ed443b882d0f5e1f640d8827706d20bd40728099061e0c641558dc11b52375401b823b05621744035825b1bb6376407586b90a6a36540fa8dc881cb3fe43c4876e81331cac394836906de0d7437982f51a96354c6aa8fd916ca1ab402b81e5064d00fe0ee85c5036202640a9803f09ae347a04cc4d71a4500fe01f8485036209dc39f874106d20dbc1b682f50f5e423c1238099091e12444ce8be68133026405280e51a6a349410e915c848f1ed443b87af211e036c06780670eb60d7437982f50e12142429d8539013202943b98479016e02e40728d3b0d3a1c0469286d1012a07c441741e586860ed4123897d03ba021c02d82c30b8a17bc8ae850905ee2d9402a8d211a7a07946ae42f79a9634b46bb81e5814a07940a942c38aa21cac39f87411d121f7c2f984bd1aca1b84334802b00320bcc0cb814a80b70ed439f82c31d1217cc6a58d77043a016a161c7290e5e2a145bf83d2836309dc395872906d20dbc1ae86f305ea09b403e8077008e0c9c0098019009606c46e98d4b1aca22ac0c88fc102ba1ab46bb83431baa0ed40bb805b80b636520d8c2f506ba0da41b786f300fa09b419381b10e2507de1ea83b6836301dc00c8013008e01f43958729115606447e081dd02ba1ab41a183b5013635546b681f71afa016c6cf409b80ee00647e085c500620054023807d04da1d6c394872f02ee17bc1e981db22ba207c284809b1ac634f46b08d5f055e1a640d88a9481371d040d782c30f26026c6a282af074a2a32161c7a720ee04346ba818b1ae10aae0288b6484ef1bcc4994259866a1c0a105c4190d5d071e20581fb0809070e07e85290c7d024620c840d1599021620b8419153902062698faa80f3020436381c31272071c03c89d70102070c36487510112004c0438025010a02441cf8257083609cc1058923120a2c64492868504b21eb4480838705a63cd477785f91f8509661ee88fe841702040e386c713a2004c01281c301220e7c13980810d8e275c1b985b105860fc2048c1c701021b1c4eb80910b6227444b389ad178a0d5c1b9828302e20b22104c373059502460e380810d92241404888fa838f02043638bc7038e020436386cc838f1a240e180810d8e275c03c875101a6009c04385b1127226bc58c8411141e22c416990910846264c1c782830e9640dc4ad41c381021b2436389d703860f8c484827712cd070e4eb8dc3150d0206040897903860f8c4f341c3838602044bc89d7002600946e1837304e616c416189b4838702044bc83e512390206040891d01220f9c4f34091802600942a38beb1789020634489c113ae01e404089ad178a0d5c091814302760e3c1038a3711d2071c2c78a2d0f8902064eb807913ce024404086891382) (ReplayFast.packedGroup 6 0xcc35588eb051a05bc1e48d3b1a5e349c695869f055e11445954033829a2dda018c01f000e081c019801780ca1544034836906de005c3d280310045005e032855100d2077401f80010eb60da41b7835d0de60bd401a8017050e00c47ea804502ea076c193809b007100c600c8fc10b8a00c40ee800106de348c0bc85ef02a6013402a806b22b900d656d8b651a4e34b434c82af166d00ce01f800700ca000439587290e5e1cb41b4836f06ba1bcc35580e505120a34041801707a63c7c2f480771a76348c6978d390d3e171c66b401f800e081c1b4836f003e00d40198065003a1cac1b4835d06da2ddc0ad807900d222ac1e687c2806b001c0328035040e1d6c33f836906da2ddc0cb815b16c201a201ac01f06d20dbc10380338f3a05f2011c741047e09c200fc0011a6d001e003836d06d2018c3a083b702b601a43948294800f0da41b681b0800300fc000836906da00da000c03f000203bc1b4802300b60c3405287411336007c1ae86f30e1200cc01a80071a962a943c688590ad614f42a185411ab2078c40340078de6008c02d830d06d202940008033006a03bc39f87410e12015c138823f1a8e356c2a290e70ad6353442b86a51082424c00388a0806b1cfc2848d9b0a1203bc02c87091a96142c5528d4f0f061e3442c883d1a9201fc39586e31ab6033c44e8545066a35646a6856f110611a431d84b0806700041b4802300b60c340528741003a1cfc17a8033006a144405f81ad124e00e60258d64806b03bc107403381de1cfc02b803480030da4011805b061a1bcc0af874100b6266c011801f06d20d7401f80330002354c6ad854d0a9635640f18094800300fc01980b906da0da400e801f00b6008c18680a505ea01c410780bf0a1206b40008039015e01b46f5854d1bd101b62a4850f1bb500e66e9850f1bc900ce011805b003e00cc6a9872b0e82266c394836906ba00e445586ab11d6042a01cc72903ea1d92019c2f501c6083c1b4802300b60c34052874113360164395835d0de614240198d531a92352c03f80390dc6356c46c83351a9e11ac0368783107a220c3e381dd11563532019c50906d2008c02d830d014a007417a870900e20004039850f1b82376c019806d0f0620dc12c40738e7e1d0405f81ad124e012c6b340018eb61cfc3a0872d000206b405f4071861a1cac37986e28003140441d850501b600040d1861480b7008c00f805906de0d741b686f305ea0c9c6a2808700f6038c019803f00da083c05f8783035a09dc6d7805b015e36d46d48db30a1e15346d6854f100235d40f7888306760ce46d38da303ea01943eb402384ee008a025c73f0e823a64364804a8047008c18c830f1b4a007c395835d0de636bc02d803f0dc636d419a80731b56152c038407386320c3c6d280830eb61cbc396807280470c641878da50106007c3ad872b0e5e1cb41ae86f3016e02e40778daf007e1b8c6da802300e201ce03385511156043404a811f03e2071c6d686131b66369c2fb8d8280e336a46da87091b5611a43e3869f108621dc38240238e7e2d9a00fc36906ba0db400f80eb01c6364485d8d42803f00fc01180710e7e0da41ae836d05ea007c6d78dd321760c3402b8d53014a00d66e6820e803f008c038801d0e7e1d0417a80ab01ce007c6ca8d4b017e06b40dc89271ac9007e1b4830d014a1d6c39f86f305ea015c25185090a6e007c1078d42803f1d041b4805704e208fc11b801f0e7e0c3405284a30a12007417a870900e6249c1078d491a8e34f4198803500da1e0c3c6909d10b20b5c076856b02421b446ac80c11a7e3fac2fa895280e71cfc1b480a5094614243ad82f5035a075c05f8d470242215c84982a100e5048638480ed0ad6356429e81fd00d1039e39f87411b2236a46a280bf035a06e46b18055029502ae011873f063236a4028849d00460c646d48051003a1cfc3a087091b5a02ac03680351ac6052c053849a815714fc39f878d10b215ac284849a804701c41b4835d06da0bd438480390156008c18c8daf09aa01b4849878d10ae04840738dac82430da418c8daf061e00741ae8709108a21640768db30aae048409885090ad615146da41218bea183c0908d82826313fc2f38503005a119c6d58b190512150425986a31b4504860ef873f0e8201b44a987831ac64474026814b035a063c6d8811102d235d2011c2f506da0d741b48071015600e4242875b0de61c2429d80231aa6351426a830d014a01b43c6885901da033c6ac40e78a162b2a067c72b1ab61b8c2a2883b0ad6142c6a74023803a0bd401f8039019e008c6d740cf80721cfc3a0806d017e1e140d681b9211e249c0738d6a815700e46c88d9d217613546a180238046039a038c72b0e521bcc03886ad0d5601942a88069019e2a22038c03f06d20d7403888eb051236d401681911b561a7c0554071807e0da41ae836d00e242ec18680a50322042e0b080ab96721b2467740719b6a368c35082a51671016e39f805b093501a63a0836f0de60bfc881808313360c9a02dc03f06d21bcc17a85090a4e057c186820f1a89008e5568792803b1bcc389801d06ba00a41b487290e5e01a408a836d0e820edc1ea8289076a016c758810b00560054011872b0e7e00fc35588ab03ba128401b8d7512a236a201bc741055a1f3a00ec3690e521cbc034811506da)) (q (ReplayFast.packedGroup 6 0x3a5c67986cf1699008e024823f0576008c03b82870196011426e874b018a018423f838f001a0ab2040c4c9010103fe7ef80ff08c9137611f804905760a1c03b80cb008a031403084dc89db182c2ab87fa88a3104c22844eb8e7a13962d485a7005d138e2718b1507ce3062271c3e107be2ca223fc04904e106c623f842c811b02340d88e410a223b7a26ec74b047e1aac138868f0559134631987e0898f131c64944cf8afa1c5a265c0c90196190c43f44c787c62f7a260c7b7058112ce6498af9041a33b2258c263076512a6021827507a1128e06580dd0f51127634986950269125e21b8404850f01dc065828689231ccc39886150eba1b8a23dc69309fa1ba20f9c1ff03e6118445f447183ea116c1a0844b071e1d1c1ea41d388e2074a23bc1d303b6188c43c447194e206aa237c1090b0d119e22f8a6b08c9115639a87390d5911462c78753149107c634286ff0d3207c221fc9ed0df626ca07fc0ff0f4910be19a8bda859f004c583408b81160b3a0a5c02b0032052a212c6c90d9e323220dcb290d8e2c8a1f9c1890b1e271458040e381c6206a0dcc77f10f6123c2b286ff0cca06e428c41938b42193c75387450326178a1f8cae50b810f6e46185d303261df21eccc8d07a70f8c5ec43cd8ffa2ff21e4c82115f9047636186cb18ca104c57a4069823a01a21e2c7390e6a138c35643c18e721cd435683c50ec906a60d48618876f1b9c64343b58bda12f42ac898f098104d609a8141005d09de34682768617081418543a98dd6237a1d2c73712550cd619a838c80b7142c02d43858dea371a098c7490261070e33381c2870318ac3b6437f8c3a13b21b7c68d164d0d763a48ac286a31bcc406433b8e8a0e020fcc6eb03c106ae0fc81aa8673018455143359a661372157c6c710a50586238847b0b81042e307810a81df0bac0b082af01ba246c25f4035806a03bc7cf41c5931e07141c640e582860392198c58f114a08e4439818b0bf50cbe39283f8800f197c2fd855b09b6001a186c62314bd0106379804086172e7c00543098d061a2c24b430786e224fa182c437201a117a180c2270ce10bde0c2861885e318a43cf84a885db17c422a42e58e8e145c1cb844107b508760c48486815318a45b44051883222da002c2d70aee1bc410e87630ed21c5c39487470682112c16b85770c4e1bc4714803d000a14dc02880f901510b5e31389648587227c5fd40ef81de3eaa158c49b094201447f442af85e20bac34680dd097d0ab60a98ac6854b194c15286170c2607ec4f242ab81be194414ac295054b1d7403942958c2e184c07087330e6e2044108876b0f661ba2146c28901be194c58642898ca21d8a13fc41f01263ef4185427783c21ba4377804284db192c14d425b870e103c1d44259833a0e12123c2c104770d1c147423788721d92110c0f702f106ee439886d114a21ec0dd8660841f10e408f42058dda3f2a0a4c12f0dc610840a441fd8c6e12b20fbc7151902303459086b7155e31fa0f8c8a30eae3f0c443880f0b5a0ea20f7ca6119a2124467d41e9838a1aca0f2c6830e4d078e3a182d483bf019c3c341a9834606a40fe86128363023476c4197832e06c45a141dd801a12f20e2c3471f0d06d65ec8bcf092a2f420d8c8bb032e123c59b4137828a04dc42841af80aa03c20cbce93117506463a18766831f153c27f418b8a1622ca0bec053009e076208cc119078105ee31281430b7a1cec2ce859f04ba0ec20b7c6f3079505b608b81a48137026c36586c70d7e34620b5c645002d058e3768e0682c300b473d82f082bf13d43ed415b8052005413741598dde0b9419341558de23eea086c1450219054e56e84ac829b0e3c09f83b082930b341fb41318d1e12e4355412d805e04cc55541218dea0ca208fc38f095a40ac22f83d100a62482086c2690cd5042e0fe83d881df00d426a8e2481db1bcc37a858281d71bac23b86e081cf0e1c20e825716ae0b4c50f81b5075103962f68590819f107c2ae40c1883e16d205cc02f0d2a0ba405c40bf82920dfc33540b989ea11ba05bc26902920ec2055c1f10602193408b81c4814b1d4451a409f8a661bd480086210a75026e096860c8133160c7f1807f8b06189c2c3407d8a0e1404310861480f71a9c354873c80e71d8c39886e080e31d2c14286ac80db1a94259406b84820c34176406983fe058a02dc53f08d6139202cc6bb0d96323a025c4750f99011611f82bb051100fe37887148073027c0ed403788821d9201ac0351c3e133c7d24035898e132c717403388220e242ec40318de60da4191401f8baa173c39e401d851a395c16540178c460812003c62f0a61000600b80011a6e005c000836d06d2001c6928b770e521cbc379816d07aa0f4c03281f500d21c4c394872f02da0f5403286750aa2026200bc74106d20db41db8007003a00d400e801706d200c4030872b0e521cbc0be83d507a607d403486ab0f8500761b483b50062001c00e87290e5e1bcc0bb816f1ae60f541e9801f00fa36446b0875b064e076c40f8d81035e3f9c8ab818a802f0ed4394872f0de600cc0bb816f07aa005c3894033800e00cc01ac16b1b3d00ce1b4836f06da01dc00c80310de605f41108fc10e2500c61b4836f0f39001e3a0836906da096c0038522803f01240114007803e001c000872b0e520da41ae836d0062) (q (ReplayFast.packedGroup 6 0x7dc05f80ab072e2eec646849d87ca0f7435b8b23181e03cc647439785ca07dc05f83d303ee0b9405f82e907c61adc5ed868d07c607dc17280bf0b361cfc3a1873d072e094a174c135015607dc3a78c9107c61934161414180c21da204bc011012d04d60a182e50c3e166c05584cf026a186400882e5115202ac0a184cf093a07dc2cd873f026a050439e84030dd10506172861f0e7e1d0c3ba809a826b004417288a9028207dc27e813511920ba40308404899f1d3c24bcc9107c60b0a11ac133021300442b34061802207dc222844105ca02ac3a7806113a2324460783e107ba2c8c5dd874107220eb41d7879504be099c099823480c301840fb844107be042211ac25d09ca1a4c27e873d0ec20a52084cc310d8630aa030c1f7088a110417280ab0e9e2e6c1f182530e820e441d683af00c20f7c61786eb0eea1c541e587130c3a3f7c2f98109046a213218fc4fb05550c1608586e085cf1a4c55b42e58ea202ac64481f707c60f7c5ea8c2707221e5417240ab899e07dc3a78751060a338c151888f05ce1cd4398874701ba0c7c24b9003184e02ac293c3dd17a90b9e008843708120a8c59e888f0e6a201c1738496860b07dc5128011099e194c32881f7086e1024182809a8a471bac38a44cf9d7207da1bec98f18cd07de3a981f718b23acc285875306fa07dc62c902d099d14661ee8bb0899f00443a981f718b21d3c634875118c226bc1be8b9b1d661bac29187310e862a9c0b186e118ce1edc27d87df0a321da44fb83770e2e133c4538d971b421a946c9451980221d443a98c610e9e31a41be86eb0a461cc437084fb03ee31644d786530a31148e00887530e9e31a40fb8c590ea231841be86eb135e1d94144843d0a33403438a450d97620f74603848988722a5a243c6430cf107de3a981f70e8e0f3e1ef8c0683ef0f9c1ef81f706fb1d4c19ccc6b0d8631920fbc0110ea6301c58d874f18d21d4463089af0e121d943758289089231942d981f6863b18843f641c1973e2dba063c011063a122417184e480cf106424340658ea23f1a031c011028a1c32030c061181e0f7409d8bba80c30f8c09d825280bb1d0c010c6430ec50046010801106fa0704483837300ba2842010c01100420df4031402180421b2c02ec6c3140500860e0837314221b1c0e0837314f50046008892f038200842ad837d0a1a245c4838d99018e01746e38465121a2444103858f0cca21ec42e83cf123100d637686270a590086030803506fa0194010890680cb0084031c6c71231008601081c080c300d40a18010806b0df403280610672019c03080350382141c1be806500c2018c19cc2c9120d018e0e0806100c614640bf85f306fa24bc574806100c605e447e83dd11f225cc35f8338806b36e401a45198382018c030823102f1143612581c08a0f05cc232437d87c20df4367899087ff104c10e43b58eea002a1c0c6ef0dc50df657481c0867f1d4445b4121814e048219cce35123d09fe2298a38828f051c3f38b10838307041ef8339157609fa19cc9910d8e267a13fc6f9038209fc4bd83e3038109fe1f1896284431bcc29641c1939a1b1c4f14161844e0ffa08ecac101af0f74554409386fa2d7420f8ab48043004400dc73f0f1e0ecc00d81c10e761cd439c83950042097419c83b500ca0b2435883730135008600d85ed0be2024c3a983b304a21e3c39a873b096240ac13381c1067e407401083810442035c0b08507023a1b0c3658af5197a339c5c588a50ad209fc44089690cc9141e3a983c90826141c5cc8cf31a2a33fc13f89691171141e20987530d8e33b466d88a510e61d9421d843d14ca05dc06f828919c905863c787390e6a0dcc38a875d02c21aaa0bbc3710a0d035e04d80d706e60d5c0bb82c8851714343c7873b02860ecc14585110b810a2e286801b0bda050c3c7833f076640743ae826f00320ed45dc902b07660a2c39a876500d211c438a80448a23015c07444719fbe11c40bc450d828612c455980448a0f08b423241c1828640ac80e878a8037050c81583b3203a07040628bbf00361e940bf41c182860ecc3c7873b0b7e015c0ef85bd0c561d745298735067e070439c87350d56026a282c41108262a721c5ccf106662e2a0e0c0570c0609bc1bc8337045a18fc3b1418b869e2c02049c143205640741c58093038217c44d140938286141c258878f0e76024c2e0861f0b7e17b47258b110a0a407428687510a22062c6328acd18be2dbc3618635083e31ac816902883171d44363856515a631c45b887dd0f0218d420f818a8a23316c3638c6c8a1b31843638c728a0f407428386c70d9e2c72283cb1b0d923192049d01d028640ac04984b10a0e142e58d83e1180d141e80e81432056024c25885070d8e3022283c3e10d8e2c72049c1430766015c282901d20560e2c3c78395067e141c04989bd005d024e0a183b300ae12143c783950e7640741c0847318da08845b88c650aca2b4c36b80930f021d446ab8c730b6e06a2283d01d02860ecc815878f07161b1c02b81df0d6e2ee46334221828640ac316901f13d2088c0ed87bd0441141680e8c630d8e31da19fc3930f1d035e14780cb01ba0cfc06b450388922cb227fc9f7025d00fe01f863e83e304a40f844dd960a0f9c5dd447f87c62b5a15dc3dd18610a1e1ee8bfc83930f7461540458392) (ReplayFast.packedGroup 6 0x3ac2098b9f15ad070604884170381041e08381f684f710442078413170a2f4413d8aec820f041c02f82e70136011419c83250d863394196882b05761d0c11b432d8e863acc1748c310eca2e44210832d15f227f41f9432d88423acc61883891c2a1bb41998cf8864b1d0c0a48bd907ba08dc61541498e86016c7598c2b0eca0e2421082e907161d5c3768ba30d1a078441181490fbd0b9e19c827d0822103c20986c3172220ac13d8820841f1d1c10742b197122f5413d8af084fb1044207841317162f6457a827b8e822e7a083c10703ed09361f18bd0820f041c1268cde820f0ce4083827d07d602cc008840d00b61d5c411809b0e86011403c86c307be30c414183e310560e3c15983d11722108416983fb031209ec1e4427d8b1e016c6798c8d19e2103445187bf008a0f7c6158a4902460f4c13bc2b30ac22e2c12882d3112d09363618ce483d70f8c5ea410780be041c0f586ed00b6011404d8ba306de1a340f087d505060b34059840d0eae208c21181c38d8630c2059c6c3192501960088e7b0e8e1bb431380b314561d8c22384490c660a7c03284db056214c2083ccdf18ca323420683df18561fbc67780110dda078427784db0d1a1b8c3a3858f00b6070c0328a49047206140c486330246121457a876b0c5e11243eb810703a905061a2824f02820932088c7db05ce2a9a02fc11100b6017c65c8c5b196a32f42c7827d19060a6c13b838d02a210846608685112620745598b83082223d214dc3891d66308213eccb90b1e32f462d805b081a09dc4c7863302a23304342821d15d600443a189f500b63f0c3648389070e2cbc6108bcf050609ee81581370d5909de65e86b7197d09d6291832d0e25017e088849b04ee09d413d827d0e86263c1c68eb308420b74520805f19c6309c1c48ab306662e2202fc011071a10ec21e8421131e18cc759805b0536333c4fc8c2309be1a141c4805f0b26331419d84ff201a0ccc5c286f3066e03f41a8905f06490a6e2c78495071a10ec21e898f0c663acc02d80790d922acc177829b09be1a142fd8f6f10de0b4c5b182e58712224a14dc011156618cc02d8b3b171e0dcc208871906620a6c675427d84f609f435b8ce084fb09ec17283d70d6e33d426f8ab3171a104413e43d78d6e3332172c6eb0d921adc3018b3884f7337c665827b19e20b94677838d1d661084615838915660e2a172c4df0b1e016c3438eb318560e2441c888d0db60b4c5598b8a84f709ec3a182dd8d1a07e42f386aa84f71bac67786c10c062cda13ac01104ee044424d805b04f627ec66f8cc705ba322420688b710be22bc669833b05ca338c36486b7166a33844c7838d0a420cd4319865719ba1bcc2d99029171209d422b82d31ecd0b9635b815119c109ee13b811104f60f5c1728ccf13f2321426f8685081a16e41698b850d6e1bcc19a8ccc85cb163c172898f0c660fdc64889d109be17ec4388335111a1bcc4608b7287ef1254206823885cb100c02d82e487af09ec13b811100b60f5c642840d0eae208c35b8ccd131e07e41c68b190c66136c21082cd00ca1c941fb43d782a209ec1eb84038d6e323a1ebc49502221bac13b805b081a1c4c2ad839d09b620a21cec0110dd61c4c291893d00e61b8478f87310ec909ee13b811100b6332c646858f081a0e6c67884df0fee3f24319898f19de1a1c877827a87371bac50385230e261d54196c0110e8e28ac78f876284ef04446328c5d18c212542c78277073631a426f86b718ce263c319832d202617ea1cdc6eb1d66301c1f08603163509de6308c5d092a08e462c89af082e2dbc37986b7066a319a0cac0110eca10f4518835b127d0446088819503ef33443618cca832b065402d809b067207dc13b8ce505ca324c1cb858f07ad0e5e208840f17220e5c5ef42e58b1e12542068a3884ef065404d83390d8607de66f8cf10b1e09dc64682e503ed0e5e02282e984c60d941d9839d05950b963a1840f17b208dc615841315ea10445c583e117422cda13bccdf0b1e10340fbc9fd1f9107ae3618c6a83cf10841fc41c393fa28d20cac09b02a32e8c1b785e704ed050639984ed0ec5044666186c31979043e207852d17a103ae208840d16e502ae0088a3106e2119a036c251024619aa030c7450041016e3a7805b00da018467a406d8e9e016c35b8cf080b702ac17281f70e9e1d4c3a880eb00da050432786530be6054431086070c0a126c28b8d8f1bce375c404846b1afe04440f381950f82212402d84e71bde143c0e18d5680db03ac05582e503ee1d3c3a881510c42126c087864f0c0e18142f985171bce375c23582e903f21f6c6fa87b90f6e15246f08dbd09d2211c036410f82a207dc108898f01560b94310849b0eba03ac3a98751026a2e6c3b180730be61cc43b986091ade375c6f98df5154e37846c7854d0f6e11a408781eb1b7a01b441f819482a303ac05582e502a2193c2f98d1d0eea0ba604d80618e8601843b2415182a21d8c394877482a3026c3a180610ed504d64c7809a81d70b94321898f017302e404d40bf8e62008205cc61d0dd610ac01040ab85ca166c30f81350b8222a40fb82e9015602fc008849f15b2068405c40bf83ee0b9439f859b1152187c09a85c105d202ac05f849908e603ac04d40bf80221d0c346873d07320e6c464815108f6100c30c40ab85ca))))) (q (q (q (ReplayFast.packedGroup 6 0x40c42594237820e019407e8137000e08746188c93081a1884022809b05060dbc1d28cf90c26136c1f182db17be0b4c1598b90843b0f7c64941fd87be308c818824c83df08c44df414981d60e143e94137826e041c6684137826e03f4032805b0d8607bc1cb88b70dfe28e4442885f024616b4132825107662f7a09bc0fd026e1b0c668413781fa019402d80b3081a1b0c0f78a9b147222dc0918721110a0f7c34d83e3186209442b0882a820f1b0c07ec065000e332c08380fd04fa33cc02d88b710d21aec6778743026e2f641ee8c2b087224b4319864f19aa16342e484a7174a011209bc27d0d7633bc7598c2b07c2052459b40fd991a0f4c646806501fa339c0088cf307be30ac1c787470e821034503805b0eae1ffc35d8cef008a0acc1418b8b07a20f541d2836f069a10842b18cf1106a09dc106813715e9041e6798065000e016c65e8107191a07f45ec840f0efe21ec10e8ce70fc20f74319892d18550876321892d039107f60038065020e323465e8cf300b603f4673804501360ba45c584110efe21ec268898e81fb03f40034107997a0f4c679805b01fa339c2b483df041630ac8188af481fb190c09a406598ca001c19c806501fa1bc46e38bb107ba301c21c838d020d0476321823105ad03f6008800718ca0ce40328c5d135e126c62d8495023a1adc3648c6716361d0c1c6833506e60a245cd8ab308761bac38c89f70be62dbc17780fd05f50196032874705121adc3648c6716360a0c5cd8a98824b1d041c781dc823b190c1a841078d6e319a032c3cf18b1017e00884e10aee1bc43258890800f004402f81070de2016c0328007198e31744fc827b024a33244528873024e2bb45328cc506760472093c62f1c2a1d7c5e8872907ba08dc61141258de2189c2968bd107ba3acc611411d89fe03562bd83770e35001e02f81070de2001c4fd8cdf0d6e0cd4670400780be041c03280d505ce001c092858f0a0a076408e821d0b1e141402d838908a608e208eceb3023904961078505024a049c37881fd0a590bd639a873907260ac63b28fd1154d07f62c783f703f9087602d821d0c661adc12041278b1e141402d8eb3116e08e4560869705c904962828af5140e3acc6158389140a28042c786f10a12016c22882391f86049c092846d06120cd467741d997b20f747598c2a800f017c08380650de238540038bd507ba1224613400780be041c03280d505ce1bc470a81bb05ea163c15886f100b6229411c88731102121435b81d907ba0cbc0038633131e24b4616432f9d6630a2158c4e105610bd63788e1517b20f742448c2a85cf016c6328c6116de0b9c566841f05e62ec43a08eb302aa318c1be820706ae142a179c41f0fd10b9e3788e150a190ac600886f10c5e1d7c394857705aa293c325900d0e2d035602f810701aa01920fec05b116e0ffc31986b7131e30b467a868505c903560088dc306da1bc42958379045a03544fb41eb8a32301a032c05f020e1bc402d8065198e31746658c8504f60f8c5e88e1515da0f5c0c6c8b1212206244c7838d0c66108419780668253016c814863301171adc4c78ccc80cb041c02f806507e604a40c680eb00b6022c66f8c8919ba111c578408b81d6016c2c781eb01162b5c214821c8117163c075805b114a220435b83df03fa090431989b307c6022c5544241931e1d8c3a38c2c83fb016c5798ce913fa08720f5cc8d19ce2bd40c4843f0c6618d42578cd4831b017c08386f11c2a07ac02f810700ca04a41f9858f01d61bc402d818d03fa322c11c88b1114a121443588810d6e001c4fe8c8e83fb03ac2c7805b047222c4452848510d6220435b83e303b31bc470a8bd717b627f4003418d8de238541ec412987e60194083805f03fa0ac43e9812903d504865cf8729000204843858241031a0bcc0e0c3450ec906360088b9f0002109c385872b0e521bc43b283a905c21c5c4d387628253163c02d81290c5e07043f8847e8253163c02d81d9177608e44588a49090a21ac0918129031a2b5a0ecc58f00b608e44588a49090a21ac091818d07c607020c6c0a7031a076426d85dc856307f417a805b073e1d04173808b191233741588447841a40a431986b7131e3382045c74105ce1bc470a805b01162b5c0c48a35085318cc4c784028117163c3788e1500b608e452488a5090a048c44086b707be022c2ad8429043a082c319898f19d110a65798af713fa197a045c05b0eae1f2c458886b0de238542148189043a180431984db131e14cc0458ce8885340ac56043fb84420fde378839d0a361c4a0feccdf191a339c1e986f11c2a2bd40c4843f0c6618d44c78cd507be30ac15981fc87e7041c198805e87931d040aa43318aee1bc4389432d8d1a26aa0f5c1eb191107062c7805b15520ffc31986b7131e2f6a0d8c5770de22e7c000871680cb017c08386f118ca31640e08b6f082e019463183e3176238541e4406598ca017c08381c116de31842c785770c4e01941f18bb118c2016c20b858f0de20f7c51c86b7180e12146338531131e06c47f54065882e318402f8065079d07061988c63065a1bc43a08e1503820f26566820d06fb016c814863306a31adc1be43318c4e0884196c3e3176106ee208840f16a906de207884a836718d40db89c3204a216c0d98428836f06dc0dd89ec864b1f7c4d542e7881a) (ReplayFast.packedGroup 6 0x16346798a0700b60f8c5ec874107221d7c516886f111622dc20b8b8b021a1bbc678801719be190c06340179446137c3198771131e33ba003c0fd00ca001c00b8061199609ec039811d021d01ce0308ccb01fa005c032807315da09ec6428331018101ce3788e1517a20f8c0938c8480c3001c00b8621024204d400380fd002e048403086210de2022c29680650252057c0398079029101ce0db8dc300b622dc458885f0d6e01ca0afc1b700b62bbc66c8bd3070e07c2094c00701fa005c31086f10a5a019409081b700b6335474c803a8243004404580fd002e1bc400386211f9a1d7c10a87290512048432786d509fe263c27887730af6089c05082551d5202d40ed4121800e005c31080fd01161bc47e68215024a04842968065025205260dd805b116e22c442f86b700e60cd466b4073a00a1a5c039412997b20e1c509838a8117001c00b8621011604a409ac64f131e064a094c00701fa005c045833100ca052409486f100b61dfc43d86b7026a058c03c815e82c7321c577816191da0cb20afc05b0d6e09341208633066a40a457b820d191d04d64ff833519d1018600886f1127a13d40af82fb00c20a9417082ff20360aaa094c00701fa005c045833100ca0524378862100b632346738af519aa0f642c6820b147229241ef855b090a048c615853b0e3642e42b0408b800e019400b80fd02921bc40908e1500c20f645cd805b11621adc24b8685076e01e4039c05b0b1a1dec1c3842e80c31bc427a815f02c6093c39881c0802f03f40328007002e332c030807315da104c087801113f2190c09a407380c2188c039808b021f332409486c9040e0d5c598408b8822043c3798b8480c33214206806115da022c060ccc9041a04a2045c643011501860fe8c84802f001c5cd8161002e018407e806515661414060821d08720e3402d88b710be1adc17340c18a0a016c65e8af519aa33c45c5858d05a6292406081230d7a3a6209ac1ef0afa15d409a4161802e018407e8065000e1bac49e8b9b05f605840ca81d70a0a016c45b86b710be0cd417341d7802224f419b88e7114e19c20cacb9b1d66016c57a8cd51856104c2c68ab307ba29245ec812305ea0eba0b0c011127a190c3b481ef0afa27da00bc01100c203f400381610b421d14327861b0676005c1808b0c82c3001c07e8061024a01940b0819503ae122410ec05b116e217c10e86b705b60b94173838905a20e320ebc05b082206ec5c18b8f170e083c24a86850b1a2d8c1c483c2832b001c07e8061024a019403981610be6188c24d805b0de608843af8dd50a2a12540da8685196e0a6c207858d1f850586092805b19aa33c42c681611716104445b8195145a2f641f2884f166d06561c18735069e0cca0b0ca070c461bcc3af872905120652092c0110c461bac49e87750e521cac14487650ec61b844fb860f06ee089c587816103ae1c1c38b40738022188c3218dfb149e0bbc3af87110afa15d44fb90ac80c303f4032800700c209f413f807317360492196c6b707be0902184c6b70d922ce2092c05b04ee1dfc43d88b710be0b6c35b82e7131e0e343198421026e0c7c0928a39200a0c243928333170d0c7e24a831f14b10c261ef82e505660c2465d831f93662baa184c8af0d922cca13bc40d08262b5a039c00700ca03f4030827d04fe24f45cd82fb00e61f4c13b812580b628e42c683b680e72e6c375805b00e603ac09288b685f7004406e80cd01b60c7a092c85f026e217c1ef86b705ca1d1c092832d05cf32fc4578cd685af1da43b187330e621d1c30a87b3154d01ce375822105ae1da403987630c1212441708e8311ce1c4a16bc2210c0a0e7213fc05b191a339c57a820d04fe33543a2864f0ece263c2108193106a1d7449d820a84ff16341f18bd9081a016c45b8a2d07be0e3c615427d80c203f403280070c86187405f898f03260b5c110827f04f90b5e03080070c86187407e898f03260f643e980bf00ca016c4c688b7070e217c16d86851f860f8c2f541938e8a0f6c0c9427f817e041c16b427d81d618743218cf119de2e2c34382d30b72136c11bc35900410186032800704fe018411b8b9b01d609dc13e4237800e2e6c11b806100ca03ac13f805b116e217c16d82fb05ce0e3c515842106661c9451642fb970622bc5c34061800e03f4030827f0c461bcc110875f0e520bec327876285f7126c2f982771ba909fe64683df185640c41e94061846e03f403280070c8609fc1778e6300c2003c16b42ef8c86123216bc0eb05ae0b9e02d88b71162217c848813705b60b4c21182e5984222bc61242db998222bc66c42d796e60f7c5b1427f846e019402d8c8d19e21034458909107a6001c31180fd00ca40c41108c2b1c5a2e2a11bc0070c46126c07e8b9b017e17cc11b826504ee37543ba427d8e1e016c45b8a390dfe22142c685ad04ae2f4a13bc495036a0f8c64142658e821dd211bc39b191902fe3218021017e1da43998747154e1ecc56a421d80b62e3c5c38b630d0a163417240e181c2185a09bcc83115e321a09ac9f70ed1041e3a3802081fb04dc07e8065000e016c0838cd1043a04d43278cdb0b1a08dc1268c310e8e10e4022809b04fe0a0c331424d8b1a0e2413f42378822103c5c8838517bd08760838065000e016c649840d046e18cc3218ced043a30c41f1902917be)) (q (ReplayFast.packedGroup 6 0x1b0c0e8401b8286006c14541dd87c22c12053c0a70641074603981d103b1075e0bb801083a301cc0e1ceb3185600041f08b370286006a0e0c685192106de0c48a6513ba321c21085cb0506100a0d9cac103662aa2033c05b00be2f545e987470312164c2d78066822718942cd86d915aa190c08940b58e8604a439e407380e600040da83df07c6070c3a38079008a026c415806d0506050c1c7842d07aa15840ab80b4836b00043d183d90367050c8154091812209dc62c41b18caa0182068c43901a203ca0cac64b0ed1042e32587668157078c05540fd821a4212075d01d0001017e02f8c0f07ba2eea04ec0eb18b2105c5b7406d8e6e2602003c62d05da04f42f882250cf202740ea4001800e000403680fd021600fe0a78437139e102401f837706da02843b287690e6a1cc43288557080a400c0d28029100900fe231822d0ed200fc38c414f912a223a085c007000201b421b8409167a223c1bb8363043e0c4403040fd886e102415f80fd06ee0db4090800b0eca0e743b487350216400a090c33b024103f621b80fd05f21d9207ec43708c6085c151814f0ed21cc42a983a916e9030e18880a080db001c00084370eca1d0c04d4039883a107c5aa40178c863ae2004c98f0c96030a000c001000e332c64283df0d6e308c2bc8ccc800300240038c8d000212745dd4001801200046468017000e1d040368c830de20c2c3af8621191200e43648b228073163c02d8a4b007203f2036c9d100b6125435b8c8f066a1bac3798c91001600e434288b7110a1bfc036869a802300445184193802213aa0bdc01109c9058e00882ac82bf0044178414980220a3209bc0110b6504d6008817a825b0044096411980220462094c01110a1049e00888dc8243004427f411d802241e2025c0110095043e0088b0c821b00441ad40f3802227da06fc011158d031e008832a818700441ba40c180221bf205ec0110ce102d6008825c8167004445640b180221f5a053c011042502560088094814b004488c40a180224032032c0111179018600880de805f0044017403780223eda004c037002e0024000800707a6018405080a680c302c403083df0d6e02d431983ef0882145c1c68185014a3382030c41510c2259c37986b7085d00de0038017000200243a0803706161bc43af862100c2019401c80a780b61dfc43d83df0d6e02d431980a713662b042bc8af6814f30a42bc8ce880cb001c3a0830b0de21d7c31080610d1200443788745056e0cec1ef86b7016a195c06f82ff203501866738af519be0194319843f030a145c3aa40378002002400b800700b602cc03080a700721dfc43d87450d6e0f7c05a86330c9e0c7c11c8037184d02d64c782111859029e1108b9b0c610186003805b19ce2bd420c820d056a0192004c007001217fc02fc3e304a5002600480070166029a028c6f30669002666a83d9000e016c1c880850166014457a4001802e001c02d8001191a002456b806107922eec1ee8c0f0e8e084416a86431912017c1798b7280c3320c8238c87026e1adc42d8c8f10d61d0c4c780210c66322451182dd192100264e886b70012323c3ac83348003001c030800107c6137435b825301e62f6a000c00100c2005c00380b5014f029c1c8805b116e021435b83df19ae15e461240a78072106452586c9152500060308017000e2a040608001014d00263148e630eea0022053c007002e2a0405380c1017a0f8c5ea81b5047100060088007082a21844c686f31cc600043a1898f056e09b438b40c18c5209941108008814f00440aa81b10e5e1ca4395800908620adc16a8765154e037c200900a80c3005c0308af508320f64003805b072202d40538cd4816b00441c887450676191c06185ef056e111414887e3045e19f2030c0170c5208945488cd507a6001c02d8391044202140304017802e07da059ca45000d028620a84191551022e3498874802f02840598017000e02d41f18bdf07be022c61840b58d86028664683e317b2005c00383df1856022e220863880e702cc646406587be08446154017800e005c0608065018e1884050808b00b601cc1c88085116e197420c8c8b03663222050cc8d19aa339c57a83d919be08341c88acf010a21f2032c0c1002e001c30e80650116005c00380c10c3a0284032cc8d19aa2bd41ec8cdf08320e44042833e802f019404580070182019405a801680cb0304003805b191a335457a83d90b1a019207ec3911479005e00b80c1000e031e06380a10115031e02d8cf3191a339c57a8cbd041a106432d40c18182001c52280728183001c64683e3148a2f6205ac07300b61d041c88fe30072029e45b80858b1a28b201cc08515ae107c5b940178072005c0458007014301cc1c8858d00b628b445b80b30832208201cc011002e001c01c80c10e5a1d6439787290d8a10c415b829f016a02840048303014e124c10040b580220aa2050c011053e0894181864901be095405081d10a6e13cc05a40c19fc60814004408b8d86336a01cc017007201ce36184c680730044003874107221a243af843100e61bdc04d874303c60adc10c80df027600e2039c00701360e443a0874303c607745d14017800e016c6468cd50b1a005c57a83d900cb0e445168050802f16340038017197a016c1f18bd90e820e447f18a2d00c327645c54017800e) (ReplayFast.packedGroup 6 0x282075c10d138d035e473902e80cf15ec2b9806080bf1d1c224810a801f06d40d280eb0e8e0b540e0818d1d66053403c80010d8e1afc0db8d091a2e019c57d8629001e18cc3258643026e343402f859319fa3f241f184170bca38a45cb406780021b1c0a686bf034a063475980790376341403380d68377053475980010d8e06dc20c80eb03821afc68b874f036a34240d2874705aa130c0c6858d07c62fe41c782b30bfe2e5c63c84a905a628e424784c909a633f42bb8f74836b411c0d241b3882e106454f41a5829a069400081ab8d8e1c8a0d2c1a51d66053400086c70d7e06ac55e80d68357053400086c701d6070435f8d170e9e3acc65781a5031a34140d585f31a1216340d9849b19fa123c2898dd514723434186840d18f106ce3788e1501ad06ae68281c11a2e00040d58cfd0a26343436a864f0b421dcc31e41a5826a05340da81a5026a05340d98afa834b04d40dd81a50001070e8638d16834b03ac0e08747029a1afc68b85ff034a31e20e0c0790dd609d20d2c419041a1d3c45c820b034a33f42ad834914ed06ee7598135029a06de0d98cae836b344c0d9c6bf000106b62cb84d3147106ae378836100f2140c19d8137203601820d2c40d0ea640a440c8834803300b400c826e815b0054056418d829a05061578309055e050459b414d9d66053201bc0370e79058e58c89f11566010a0a6c14d071e1d043a5818d050a058c3478195801a1aaa0b1c07902c506361c787410e9601e435986ad001a1a440b1418b827e09ba0a6c14d0313055c1f383e309ba1b1c584416f8eba19bc3894157884a106a0a6c1570299058664286c71935057e3ae871482af0a0c22a822882ab2ec43638bb6829b0a0c3a5898f028f1ab4359868f0ad904f65eb86c717e903ae07581358d8e0002092c4b71289044e320861306fe293c27b84fb11b103ae07581118d960002075c079008a026c3a582831d6632cc1f18bfd071e03ac1ea815702522602075c2670299039e03283ac81af32bc1f18bf8818719341c883ad04be099c3a080a9823204cc093409d8b46049a048c23306e21192039c155185901b61b986030e321bc445340678be204d202fc6f12155016e1158a7302be02a2020c49b090500fe528855503c100e637581110ec9001e375812f0eca1da439a8731060a101a000c007007201cc000804100be00fa020c2a7086e10243128017141a010406190ad10aa06940b683f0808310dc0ca403980723acc003403980da019c00380730002016c5bd804101ae024401c81eb1162228c45b90910f7e202c073838901d60f745ea859b0c3e0274161868505a616e41fe84db05ed02765cd809d028d039e02d8c27173a2d8c2cd861f070e039c1358c2f0d061bac19a8c2c81af01cc000816f184e006c293404180e6001c03680670002024402080d707ba213c0ee40eb87ba2d52020c04100b6301c6138ac1173a2d8c092859b0c3e0e1c4818c2e808305bc0208af080db001c75980eb00ce001c039805b16f6024408981bb027a06b40c4806d116242445808421071a051a0aac3dd17b501b60dd805b173a0e1c036812111620ddc116909103ce117209ec09101d6044c0dd806700e600040aa80d7000201cc00382a70c5a044c2fa813d0446076c0ea80f7035605e20aac73f00b62b045b1862d0eea0a9c4588c2f18422224460414787ba2052089c0731566001a075c0071d66301c0488518813b1bac3a1868d064a07e2036c05b158230942c9806d0d6e30b2048c0010036001a033c00703b2070c003405f8082019a003c007012217fc02f409181d6001a033c73f0c5a0ed2003c073000202740338c8d177631641c380910e7e016c003805f02262dcc0a3859b0c3e1dd40e0826a828f2dcc12b83e51646322c1c3805b191222c43ab88a310d64244433880f110e06dc12d8ad70246407c5148c870c6a1adc7e185c9191e1a0425389488227322c1f28b2300b61bcc0208ad7116221ac84881b707963222003cbbb18b20e1c048805b0b32001c2f88c8715ae044c64481890b2601b4647868303ca224c411805f10de0fe43a388190bf901b64c7863307fd019e0a3809d0002016c0aa806700be0f8c26e8bd716aa01b45548b9310f60582036c13d0e8e1adc5ed898f050601b41e083d50d661e445884067813a00042cc800700cd05560a3809d000201cc04886f300820f8c5548bb107960f8c35b805b02a9019e2f8811307c62aa40338bb082ab2f540c68bda828f0f6404ec09d02aa051c6458c59000201cc048805b116221ac84881b30c3e32240c48a65190e1d1462c8001028601cc048902b0316303a0d9c00100e6024404e8155028e322c02d88b110d63164646814301ca321c53286b71912323c2cd86d9131e0e342e083a7205607a20a3c001013a05540398091036a00041ef81432056016c614820d0d6e40a44fe8c2c813b0004039809100b607dc0a1809d15ae3164316903104ca303c64883890d0a16ec4518fc304a2221c514409d800207dc1cf807301220f7c0d9805b0c5a40c413281470b7630bc2428251062d024604e8041012107de57a90310f45055603980010c4a1cfc0a185f114a6170c399873b0b3e05541aa82cf00960ec20a0c6c119dd04460a0811083e30dc41af806083a31d0c055407380e6000400d81d117be0aec759807283a3))) (q (q (ReplayFast.packedGroup 6 0x5fe815817e812324dc04841bb80a63fba071cf5909aa3d92046c5330542038c1df808d167e17345a040e3854244e41f488170f12038c73384d51cd906e60dc83bf07763b5a0dcc7991ea906c607f81b082ff29f40bf41b3926e06ca0dac3b9094106ae815838f15be05a41ea41019c2238346ff81cf1c2d033e125845d0be6033a048c0cf0356117203cc0cb000101de03c83ad076604fc03d8171020201dc23282bd037101ee03c84ad076604fc1d6839300f6086c116804505960b1c5df835f21fe037c14784b7177101ee03c84ad075a0e4c02282cb058e0d7c0da828e80f30114133825f04c601e41258fdf013608c450b80690266024403d802703a101ee7f980d080f3011403d800100f205c401183af0373115404d4079845a086c2f9826700f2026c098812505920a0403084b7017a3882092c35f0572018425b86b280f7204c2f98045030201ec164845d15ce033a03dc04506be0dc415c809b04ce17cc03c813100f604a42308181019e049425541b78aa211ba0dacbbf03a217cc0d9c0cf08c106c61d9804702e206b60808076835706040f9884c80d30ebc0348178834f0b2411d845e80af091c22f405580aa015c1d940bd817a069623783a108c9067e0b88812832f18742434187810e020c193418387320b8c0b6c40b038e05b20b0c0531d1d057e32b81b081cb0e4407240d58de20352068c43701a101c6348807080d30f1c03440ef808603ba096c12d04e1055e37781be82ab120c39986b0806f1d0c01b414d977e0dcc1ab89cf012b263c21d80950e31051e4c78743038a051a095c655025500de0948036828b111417e819082630304098413d825e1954079413181be00a4084412b8e8a075a08ac3190f61039e015850081cb08d432640cf909a07fc0c040bd8aa6263a055c2671049024e2a9876280f7060c08a818080e7195c257406f84d204fc33540638722039c326401d803a0b2202dc33b0242032411380bc806306cc0498ae2801700c4133825f001500c61d683b3028a0302005c0c100c60eba004c0090136000436380090d7e01bc018800f18a2050402d800b12be01ea005c6c700121afc68b800f18a201bc0188b970282016c0058c7907120ccc14980aa8063003c0a0803104c60da44c2405b80b61afc363806f0012003c628801b00f5016e02d80730d7e1b1c0048d0515f62e5c67e848f1a2e1d3c20f8cfd019e28e426d81c30b1a04ac684405b801201cc35f86c71a0a2bec5cb8d1719fa06ac20f805a80e71bc435f86c70012003c0a08c5107be180c0db406f80de00244c6806f0012003c03986b7039102ae363800900f70f7c0db406f80121afc363800f18a20f745fc400980021b1c03786cb001e31540aa806f0d961b1c007800900360f32037c06f00f602ac0d286c702ae057a03dc0ab00f5032e5d9819f1c32134c71140ab956601ba03dc00f0d8e0a62037c07b00de00240078079066a1d744c7874301ca051c80e81c48127107c5be407b801e1b1c14c806f8012006c03786c70d9e01ec4278b0880f70f7403786c7109e057a037c6c70d9e02ac0a686730d9e1b1c055814d01260f74161813d0e9e01bc378835700f62f92055c6c70126003c629815f0e9e02ac3398c4a81571b1c007806f0de20d5c61a807b840e22e2037c0790669016e3a781b8806717bc02d4009801e000436386cb001231540aa80010d961b1c00780091a0e00cc685804507d604c436586c70e860a8c63e8b990d961b1c3a1807900de02ac68a406f88221b2c363800f18aa0e242c6874f035a1e841994009806600043638743001e01e419a838d131e01443ac86f1028e126c1a38589032e069c0e280090be6002c03780cb0d8e003c0b081b480df0e44205806f00f6061c01187ea82c31b1c0b041b596d6314c60c8c3518962b143a784170371065e03c83350de21d6400086c70d9e003c0cb8b44834f01e41b98719012a0d5a0cbc38d131e1d0c0a383470c662d1c0cb8249163e2752098cc5505d20a1a065c131187100ce01980010d961b1c007805118aa011403c81550187072c0bb833b01e5014603c80508067000436586c7001e01e4019804518aa1d241ef81a7196500ce01980010d8e003c03c83350a421bc45cd81b5131e195c03c83350de214841c6833b001e06ec0ab80c3026e112c38c80cb0c7d055e1ef815683770cec0ea8120836b30e46298c4b186a144c62341a78676075a0d2c263149600c41e283ac82c30f744e4415f801e2c543678c2a82ab0f7c659413187be0582019c1b5034a04d408d80330001046e007829880671b2c09a8421001e04c45fe82c317522d7408d803302a904c636581350842003c09883cd0237213c08d4131801e0f745b58c530e3e302208dc74900f210cc1b9846502ee031c5af84bb0262180c0af87190e6e1ce439586f111b202542f4889b034e046a0dac001034a1b2c363800f079a273c14c41a5836a003c0d29041038200042108045001e01e436786c703762d2c57f8033163a138c21a80c703ab08b405e41b5834a011400781d5036a055a0ecc0530c99075603c810b08be22d40e041a5834a0ecc0c641c189761aca0d2c18d027e06941d641bb801e2c4c3638b14836b003c00086cf0d8e0f7c58a41a580f22ee425c80c0831b003c00086cf0d8e2c540a6c3dd1611042e22f84610436) (ReplayFast.packedGroup 6 0xd7404d401b8022067c00cc0110766011c0b881ad00820eb400883b3006a05d40b3812b1561004600c90310021006600880350066004401a80190036370c02d401b8032004401a8223003604ec03d81790f56175c0464019803241a40084019803200d4020805b002100660088795003a0004020801f018e0eac28888b500f2027c00c401f87560e441ca8011006a0d7c1b88267044605e40ae81d300c204544e5862f0fc900762dd80118022411c01a4011809e2acc00884ad009e098400e86f5056600d43a6838f02a61d0400d80f1003e014c31b401f8106007c4bb4053871e1d0405d812c809f083c008401f81120314069807f0a650046008801f08ca007404c8069009e1dcc02a8053024200d202ac57b01f214ca027c035003a004400f804f00a71a242138002809f04944c7401f820a004604c801b003a00d404e8097003e1dcc03b805307660ebc39a80550a66013c06084b5021603a4051801080a701f402990e700da000203ec097006a0eb41c98055027e037c00084b5034a01b6283806c803f007404e8097013200d425c801f076619341d7873b0e720e541c98055018209a40278001017a12e425d853300da175c2e8817912b201f441380ef1d59025e04380830d12000c59280fe803f00d404c84bb013a006c054805321ce06941d58053012e12e43a0806504de0914000801f00d902a601a84b902c5025e3a082cb00a60eac12f80970d4e0b2204ec099003600740db80ab013a0ecc1d788b52172015429987730002027e065806c813b007400d8099036e02ac04e8773013e42e402980a88157004c04180890153439c299409f8ee600d41d687350726015409f80df096a11bc29980fb0021027604c801b003a00d43a08749097612e423780a902c642e402983ab0156098404e80f1013d02ae1d58053217212ec237874102b606d409481270a66007c2d085db2002060437680e28153026401a874900361d0400080a9075a06bc12f826702e601b2054c035013212e405580c08133006c00e8035013202a406784650202049606a813c819f006c04c80a9006a0ddc09040c7819e11ba054c01b013202a404d40998e82004c01380c501a61a240018b7b0132128403c40a9806a1d240638bb9075e014c0548245047e1ac2054c741075602a207fc68900061bd44bb40c797720eb200ec93701fe15fc01a801d024a2efc1af837102ca04c400d816904be099c0b78173018e00020b9c741003e11f406f416f806a0eac0608001096a031c03085d7043605e208fc11f0bd105a61d682c707260a3a0b2c125177e00d409884b902ca097c13380de82cb2efc1d98163875a053609f80c0826303fc2bf801b093601e2046c49b0119032e32683b3006a175c2e88471032100660678018803b03fc00d812501960074085c10b076500762bf849b003a0b241a3845d000205cc03640cb824a2efc00d80ff0afe00d409883b3075e099c24d8001018212e40654131977e00d43a082cb00a60eac12f80a8824b03fc022411f82d2177a085c25f034d006600c84be81ff00d407f837306da042c3a6811f08b61d3425681ab15a1042e07f810586ee0db401a80410241040608083af0e761cd4859410182ca05cc2f0405580aa077a07fc93701fe1194116803516f6048207fc465045a00d4326817302ca1c648ae863f0bc1033e06e80cd06f5031e710855f00d9027634680978b4a0274017408d8afe01e2034c6f10a5a149438d4035811a01a401a83b31fbe41a2046c13b006901ee09d8b5a80ef15440d2406d80ee134c26b8e2e80d300d4111813b00d101ae0798768806b006c01a4057805a0e4c08440418d12000a01ac08d006a01041d9817106ae026c01a808d00820ecc1d6817100ae1f7c23282bd0479015e02083ad0e7201ac3f583950e761b843ae86ed03520542020c03500d601b404d802306dd00d60468035095a0eb41c9807b06e6053402b4035811a01ac01a83730a4500d6046825f015601ac01a82c9012e033c5df822d043604c422f8693068e08ec03084b709f21aac73d87330081025e5da809a806b023405582b9006a025c10d845b02fe0eac0638bbf02620dc4092809a818f0a5c04d4097836600d6046835f05720dc4055806b0be62de401a8a1700d2126c0998937177e04c4000809b012e03fc06587df096e1ba406387f481ff2c0c45586b2811b06c4022806b011a0eb43f5873502c60502046c045011a04cc09f806b0dd62acc747809481c7041419e40958dc61b94044809680ef3e9426c8e1e80d701dc0358091837e01b67ef80ff033e092c23283af0e6a1c64049806c80d701dc0358209075a0e4c046813f095a1fac5bd80df0e6a1cec3a08141177212dc0858b4f08a901ae03b808d00d60dcc12f8091126e069a048c373176a0532046c069043608c42f9817e80d301a4230406b80ee048c02981330122086c0b98165156642a404a845f06c62484035814108be0d2c5d380a106c611341cf869d02521acc1fa84a7115612dc38980df02021bc44ef8001011a038a04ac0770122014c0a08ab308b609bc0128094812301dc1bc80910e8201dc23285f306f207040e1805302de19ec3dd81b500f1070e03b837908ca17cc52b80530e820704359816f0cf61564137802d097907063888e42837f0ecc023817106ae06b2071c0e31c19)) (q (ReplayFast.packedGroup 6 0xb432180170c3a037406680db046226fc2a7857100220382016c643002e1874020802d0066184c021854f03dd010e30e802d1bf6012c02182ef04f100b602086431bf6293c0cc80fd0c3a00b4049404b8c3a0bbc7f140438c3a190c00b80410066184c280802b0346032403540338e6616a401987668083190c30e83ec8007003c001403b858a0622017c233043e013c0f1806080231d8c0088733005d00a60e68e6301ed0056014801504e500e637a831b000d00b63998112804719444c74011804600b481d4007802204d401c8007095a138a01cc011026a046a008c011001e0104027804306ca072c0bb8465087a00ec0698038808701043a182a3000600e63a182a3009e002401c814902a1010609a800700820e8c1ee80428017002c00440498ca213ec0134043801e014a020c373007f148c004403b8166029a01cc07506e20b2a01bc0c501d500c639984a48023003c004800b161600dc3a1868d06861d9400886e30eb22d3a005c39d0a461bac1b6836306ee1c4c08e843d0eca1da439a8729014a194c801800a805f29cc3148113009100b605681ec804708ac314879a801b0034020803b00a212b41c7800700e2062c1d74011931e13b46e5400d80220e443ca80230e8a00441c886890e8200e401685a10c9e193408f800d00c500b60088391006200e401680230e8a00441c88689000e1d0417182df008601bc0a18133005e046405a8a09001a11d408f815f0fd60c4c18a875f0c6214cc2bd8b0a8073008c3a28011000e1d0401f85a1008606ec3f5403182da1932016d047004700441c886890e82008c01883ad033a188c17c840b048605f40c9817b09260d4c36f830b005a0962018c009004600441c887410072131437781a1063a00c4134804a806300c433540398022008c1c880070e8201543758b0b0d1a2e5401c40558022001c02a815b03b2012e008800716a6025201cc7430c22372a01bc36f1615008e0088a4500220e443448741006e010c0b6802307921bc4153803f05be00ec3a1898f028a06bc03386590e2e155c1878532805f04cc09f802e8047001c0088391008605b41a186890e8200e43a1803f0306015409980650096008a01bc74100220e4401d8743007e010c0c1803701ea001c0b683430d1201540118064806f0e443448741016e04e401b40558fd60042021c64d002100fe00880070fd619341c8816102d900460218011007e0cec5bd81210192075201fc03f00110136375871680230044026404f88760e32026c0390086002434681c50539011e1a1836e808b1d0c37781e1131e1d942ab843d0cb1010e0088147007501060038044807f015401dc007028100e60038b0a806710f40d14023801a26e4011402d8c460be40ce840b09020b8c0c9401d81ce2562005c39d006600b43988aa6800f001c13180090dde2f8c1d684b1001639ec0a6400b800e098c00486ef003a07843a18a6f17c60dbc5d1803f02a2002c478836721fe194c4c7401d803a026c00383fb0011007600382630b76001c00e8369000e00441598046803b001c15980090dde098c194801d008100c60ab804d02b1009e1528294800f00ec00380090dd62ef419a401b8026006a003c00f000d006e01384a11351001e00d803b0022002449e86eb0e821d1419d8b9b025e411c0398763000e04dc22580390e2e0d143ed851b0ee9006e021803b00121bac3a082670e26006c326800702663f6c2ba857d012a1da422280b080371bac389825f0e82013c02b803300361cc4018802d154d015e2bb857300ae2a9c398876504061d8a02bc7f31fa2036432c8768809f013c27e8030809f099c12f893d01bd006e019818f0035010e01d8009127a016402b85bb0fd61bac008804f076204fc099809500863f4448987690e2e0b0405781670002113c0dc8c190d72306a02cc93d00b2015e014805680b31fac375804f076204fc0ba8133012a010c16c82ea809f1cd439c82b08077003c008804f00121a241c8874101ca00ec023404f8022002402780470e861a344c7838d038a411c32586b508961f7c1a28dca809f00440048007009e01563a1868d038a1ab2027c011008f011c02783df00a7315435d8c50809f011c36186b707be315a023c059170100b637585230e26244c016818e806700e43b140198e86011a003c019203a001c222868908861bac3f587130e821dd4033839100221e5437587130c62035c5cd85f30066213200cc3910f2a006201dc6930e86065200cc01907221a240298421080e193408b810900221d041c8808b0c9a048c3f58251084210141668407030a4074027803b07be313c6218ac9187a06f404287c480771ef46528c1f19420ef401d85f31afd013e3a083910116013c361839107be2dac6208c39112e02143fc404f8d86013a029c0530033004400c405380a61d041c8868901ca022c80e83df026a0e446258b6b158a31546208c39069a08342c68a2d10661162029c011026a013e0888cb2809305ac03040478d1a1f4402186ac80831bbc19140359c8619a428e861280673f7c38a400b811211e400540318d26200a011c68f02a9007e0408fa5099a3e7a00ec1cd0981006e39888028033226436180308023004400c84ad033e40aa00cc0190122004200cc01100320ba40d84019802200640118049008200d400d83af0182) (q (ReplayFast.packedGroup 4 0x1cc4010800d087a00142488381002900163a28009131e009c57084fd0e621ccc2458007004200ac00286dd0796366c00085f30afe007a015c005154e01243fa88e30099005600a81a2804310dc3b4843708120084328814f03e22cf2014c04716a1008621b80208047194432980a080430e340a0401d809e008c03040178106021c3ae8b25030e0d941384011819200da002c05d0c861da400b8005005635e40cd84770c861da400880210e662b540fd8e830c3a184c39489bf005a147c5b6842b006a00a400e402b800a190c3b4801100421ccc56a81fb00663a0c0d1802b006b187432187330c261ca44df802d032e00d42158e03094500ce3218017000a1da408380210e662b540fd90470f7a187430989bf088604740818178805b190c30e854f046d005e05c8005137e065c30e801700421ccc3948034802f005c0028021137e065c321861d0e66184c00688d90be2052a00bc005032e26fc0ba86430c3a0084399872905f2184c0b5854f006a10ac00b8501003b003400886430ed2132c7418341068e03b47d8803a802f26fc2a780110c86187416b84cb0b050016007809b002e07d40068011017e190c30e80210e66184c56a803d0896037401e8005044a007200bc6430ed100461188011005a190c4df805d0ed203442be809a8023) (ReplayFast.packedGroup 3 0x9a800d0236000c000800501360dcc157400580060024291809a8007001c00181e3009e0014006843900be2d240088061004a004c00b8bad00721652002c135001a00144d083dd12f1001600181e30e8600bc232810d06d60012001c003001e001c00480450cda1bbc0618028800f000c1c68437001200640a840058c96043a001c003000a001c4548023007d001e001800b0006001437886210ca2006c215876501aa03ca001c00d031a008400380030106021c1b290cf0011001e0bb80050ca6007404d40058012001400a8007011e01aa00ac00d060e0632003c4fb00620a22002c7630ed20024399848b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33762 : (runProg 6 (evenMask 217) (s33762,get4 s33762 0) p33762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h60 h64 h76 h94 h100 h114 h119 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u59 := (R u60 (R u52 (R u28 Z3080 28) 52) 60)
  have u44 := (R u60 (R u52 (R u28 Z3091 28) 52) 60)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4489 u100 100) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,Z5409,Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6767,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z950,Z4695,Z950,Z950⟩,⟨(R u65 Z1704 65),Z5581,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7016,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z366 71),Z4136,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1088,Z5073,Z1088,Z1088⟩,⟨Z1920,(R Z5755 u114 114),Z1920,Z1920⟩,⟨Z2848,(R Z7339 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4299,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1234,Z5244,Z1234,Z1234⟩,⟨(R Z2078 u100 100),Z6234,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3341,(R Z7701 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R Z4532 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1553,(R Z5443 u100 100),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6863,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u28 Z978 28),Z4934,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5614,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2620 52),Z7101,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z436,Z4171,Z436,Z436⟩,⟨(R Z1123 u94 94),Z5112,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7440 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z644,(R Z4348 u114 114),Z644,Z644⟩,⟨(R u28 Z1291 28),Z5317,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2121 121),(R Z6347 u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,Z7803,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4595,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1592 127),(R Z5475 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2429,Z6911,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z315 7),Z3910,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),(R Z4954 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1815 u100 100),(R Z5659 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u60 (R u52 Z2675 52) 60),(R Z7184 u44 44),(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩⟩,⟨⟨(R u76 Z481 76),Z4216,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1163 71),Z5139,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6039,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7533,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4400 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1358,Z5343,Z1358,Z1358⟩,⟨Z2187,Z6462,Z2187,Z2187⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,(R Z4651 u114 114),Z895,Z895⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5524 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6959,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,⟨Z1053,Z4984,Z1053,Z1053⟩,⟨Z1885,(R Z5682 u100 100),Z1885,Z1885⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z7279 u44 44),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z538,Z4264,Z538,Z538⟩,⟨Z1215,Z5209,Z1215,Z1215⟩,⟨Z2036,Z6110,Z2036,Z2036⟩,⟨(R u127 Z3256 127),Z7620,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4444,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u60 (R u28 Z1403 28) 60),Z5365,(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,⟨Z2237,(R Z6639 u44 44),Z2237,Z2237⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z772,(R Z4495 u100 100),Z772,Z772⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5425 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2330,Z6800,Z2330,Z2330⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z966,Z4711,Z966,Z966⟩,⟨Z1715,(R Z5590 u100 100),Z1715,Z1715⟩,⟨(R u57 Z2521 57),Z7041,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4144 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1101 u54 54),(R Z5082 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1924,(R Z5802 u114 114),Z1924,Z1924⟩,⟨Z2878,Z7371,Z2878,Z2878⟩⟩,⟨⟨Z609,Z4304,Z609,Z609⟩,⟨(R u57 Z1248 57),(R Z5250 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u100 100),Z6270,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3355,Z7718,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z4543,Z799,Z799⟩,⟨Z1574,(R Z5447 u100 100),Z1574,Z1574⟩,⟨(R u126 Z2390 126),(R Z6870 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨Z982,(R Z4940 u100 100),Z982,Z982⟩,⟨Z1768,Z5628,Z1768,Z1768⟩,⟨Z2659,Z7139,Z2659,Z2659⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨(R Z1128 u94 94),(R Z5121 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,Z5982,Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7468,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z650,Z4360,Z650,Z650⟩,⟨(R Z1313 u58 58),(R Z5321 u114 114),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,(R Z7819 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),Z4603,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1598 127),Z5484,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2435 127),Z6920,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4963,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u52 Z1821 52),(R Z5665 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u60 (R u52 Z2681 52) 60),Z7209,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩⟩,⟨⟨Z486,Z4227,Z486,Z486⟩,⟨Z1182,(R Z5178 u114 114),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z6054,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),(R Z7553 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,Z4408,Z683,Z683⟩,⟨Z1384,Z5347,Z1384,Z1384⟩,⟨(R (R Z2210 u44 44) u59 59),Z6570,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z907,Z4656,Z907,Z907⟩,⟨(R u1 Z1663 1),(R Z5528 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6975,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z338 7),(R Z4100 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1067,Z4988,Z1067,Z1067⟩,⟨Z1897,(R Z5688 u100 100),Z1897,Z1897⟩,⟨(R (R Z2771 u119 119) u125 125),Z7298,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),Z4271,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1221,Z5215,Z1221,Z1221⟩,⟨Z2044,Z6147,Z2044,Z2044⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7637,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5378,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z4502 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1509 62),Z5432,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,(R Z6825 u44 44),Z2339,Z2339⟩⟩,⟨⟨Z265,Z3809,Z265,Z265⟩,⟨Z970,Z4908,Z970,Z970⟩,⟨Z1724,(R Z5594 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z7062,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4158,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1106,Z5089,Z1106,Z1106⟩,⟨Z1937,(R Z5825 u114 114),Z1937,Z1937⟩,⟨Z2920,Z7385,Z2920,Z2920⟩⟩,⟨⟨Z623,(R Z4322 u100 100),Z623,Z623⟩,⟨(R u121 Z1268 121),(R Z5255 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z6294,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,Z7770,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u76 Z803 76),Z4563,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1580,(R Z5451 u100 100),Z1580,Z1580⟩,⟨Z2396,Z6888,Z2396,Z2396⟩⟩,⟨⟨Z298,Z3873,Z298,Z298⟩,⟨(R u52 Z986 52),Z4944,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1787,(R Z5639 u114 114),Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z7158,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z4200,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1141 7),(R Z5128 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R Z7478 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4380,Z654,Z654⟩,⟨(R Z1339 u94 94),(R Z5328 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6386 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z4624,Z864,Z864⟩,⟨(R u28 Z1612 28),(R Z5494 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u127 Z2441 127),(R Z6928 u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4068,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1028,Z4971,Z1028,Z1028⟩,⟨(R u52 Z1828 52),(R Z5669 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2719,(R Z7234 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R Z515 u12 12),Z4235,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1202,Z5193,Z1202,Z1202⟩,⟨(R u71 Z2010 71),Z6079,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7582,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z696,(R Z4424 u100 100),Z696,Z696⟩,⟨(R Z1389 u92 92),(R Z5353 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,Z3471⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3738,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z914 u114 114),Z4664,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1689 65),(R Z5553 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6979,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z342 7),Z4111,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1074,(R Z4994 u100 100),Z1074,Z1074⟩,⟨Z1902,(R (R Z5694 u100 100) u114 114),Z1902,Z1902⟩,⟨(R u126 Z2812 126),Z7314,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4284,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1225,(R Z5229 u114 114),Z1225,Z1225⟩,⟨Z2058,Z6170,Z2058,Z2058⟩,⟨Z3319,(R Z7663 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z4458,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1455,(R Z5391 u114 114),Z1455,Z1455⟩,⟨(R u76 Z2281 76),(R Z6690 u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z4520,Z788,Z788⟩,⟨(R u62 Z1516 62),(R Z5437 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨(R u52 Z974 52),Z4921,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1743,Z5604,Z1743,Z1743⟩,⟨(R u52 Z2576 52),Z7073,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4166 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5854 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2929 u116 116) u119 119) u128 128),Z7405,(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩⟩,⟨⟨Z629,Z4340,Z629,Z629⟩,⟨(R u121 Z1279 121),(R Z5300 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6326,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7784,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4571,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1586 127),(R Z5467 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2406,(R Z6900 u119 119),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,Z4948,Z997,Z997⟩,⟨Z1805,(R Z5655 u100 100),Z1805,Z1805⟩,⟨(R u52 Z2669 52),Z7174,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z476,(R Z4208 u100 100),Z476,Z476⟩,⟨(R u7 Z1148 7),(R Z5133 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z7508 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4395,Z663,Z663⟩,⟨(R u28 Z1344 28),Z5336,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z885,Z4635,Z885,Z885⟩,⟨(R Z1630 u64 64),(R Z5509 u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2449,Z6940,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1047,Z4980,Z1047,Z1047⟩,⟨(R u52 Z1837 52),(R Z5676 u100 100),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2743 u54 54),Z7266,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u76 Z523 76),Z4254,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1209,Z5200,Z1209,Z1209⟩,⟨(R u71 Z2021 71),Z6090,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R Z7608 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4439,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1395 28),(R (R Z5357 u100 100) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2225,Z6618,Z2225,Z2225⟩,Z3489⟩⟩,⟨⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z938,(R Z4680 u114 114),Z938,Z938⟩,⟨(R u65 Z1698 65),(R Z5572 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z7003,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4126,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1078,(R Z4999 u100 100),Z1078,Z1078⟩,⟨Z1909,(R Z5702 u100 100),Z1909,Z1909⟩,⟨Z2826,Z7335,Z2826,Z2826⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4292 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1229,Z5238,Z1229,Z1229⟩,⟨Z2071,Z6210,Z2071,Z2071⟩,⟨Z3323,(R Z7674 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R Z4476 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1470,(R Z5403 u114 114),Z1470,Z1470⟩,⟨Z2313,Z6725,Z2313,Z2313⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z4490 u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1490,Z5412,Z1490,Z1490⟩,⟨Z2321,Z6773,Z2321,Z2321⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z952,Z4696,Z952,Z952⟩,⟨Z1706,(R Z5587 u100 100),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7022,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4138,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1093,Z5075,Z1093,Z1093⟩,⟨Z1921,(R Z5762 u114 114),Z1921,Z1921⟩,⟨(R Z2849 u63 63),Z7347,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4300,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1235,(R Z5247 u100 100),Z1235,Z1235⟩,⟨(R Z2079 u100 100),Z6238,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3351,Z7706,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4535,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1554,(R Z5444 u100 100),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z6864,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨(R u52 (R u28 Z979 28) 52),Z4937,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1763 u114 114),(R Z5619 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 Z2623 52),Z7112,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z440,Z4172,Z440,Z440⟩,⟨(R Z1124 u94 94),(R Z5115 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z7455,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z646,Z4351,Z646,Z646⟩,⟨(R u28 Z1300 28),Z5318,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3412,(R Z7804 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1594 127),Z5478,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2430 127),Z6912,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3914,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4956,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1816 u100 100),(R Z5660 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u60 (R u52 Z2677 52) 60),Z7185,(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩⟩,⟨⟨(R u76 Z482 76),Z4220,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u71 Z1167 71),(R Z5142 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6042,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7540,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z678 u46 46),Z4403,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1367 u59 59),Z5344,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2188,Z6470,Z2188,Z2188⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z901,(R Z4652 u114 114),Z901,Z901⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5525 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6965,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4095,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1054,(R Z4985 u114 114),Z1054,Z1054⟩,⟨Z1888,(R Z5683 u100 100),Z1888,Z1888⟩,⟨(R (R Z2767 u119 119) u125 125),Z7280,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z545,(R Z4266 u100 100),Z545,Z545⟩,⟨Z1217,(R Z5210 u100 100),Z1217,Z1217⟩,⟨Z2038,Z6114,Z2038,Z2038⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7622 u119 119),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4446 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u60 (R u28 Z1407 28) 60),Z5366,(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨Z2238,(R Z6650 u119 119),Z2238,Z2238⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,(R Z4496 u100 100),Z773,Z773⟩,⟨(R (R Z1498 u94 94) u125 125),Z5427,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,Z6812,Z2332,Z2332⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z967,Z4712,Z967,Z967⟩,⟨Z1717,(R Z5591 u100 100),Z1717,Z1717⟩,⟨(R u57 Z2522 57),Z7047,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z387,Z4148,Z387,Z387⟩,⟨(R Z1102 u54 54),Z5084,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1925,(R Z5804 u114 114),Z1925,Z1925⟩,⟨(R u52 Z2884 52),Z7377,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z611,Z4316,Z611,Z611⟩,⟨(R u57 Z1253 57),(R (R Z5252 u100 100) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,Z6271,Z2083,Z2083⟩,⟨Z3357,(R Z7719 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,Z4544,Z800,Z800⟩,⟨(R Z1577 u63 63),(R (R Z5448 u100 100) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2391 126),Z6871,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R u52 Z983 52),Z4941,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1771,(R Z5632 u114 114),Z1771,Z1771⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7141 u44 44),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R Z461 u12 12),Z4195,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1132 7),Z5122,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7474,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z651,Z4371,Z651,Z651⟩,⟨Z1322,Z5322,Z1322,Z1322⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨Z3418,(R Z7823 u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z4607,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1600,(R Z5488 u114 114),Z1600,Z1600⟩,⟨(R u127 Z2437 127),Z6923,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4966,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1822,(R (R Z5666 u100 100) u114 114),Z1822,Z1822⟩,⟨(R u60 (R u52 Z2683 52) 60),Z7221,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩⟩,⟨⟨Z491,Z4228,Z491,Z491⟩,⟨Z1193,(R Z5179 u114 114),Z1193,Z1193⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7554,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,Z4412,Z689,Z689⟩,⟨Z1386,Z5348,Z1386,Z1386⟩,⟨(R (R Z2212 u44 44) u59 59),Z6578,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3458⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3733,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z911,Z4659,Z911,Z911⟩,⟨(R u1 Z1666 1),(R Z5529 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z6976,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1070,(R Z4991 u100 100),Z1070,Z1070⟩,⟨Z1898,(R Z5689 u100 100),Z1898,Z1898⟩,⟨(R u126 Z2800 126),Z7301,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4272,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1222,(R Z5216 u114 114),Z1222,Z1222⟩,⟨Z2053,Z6150,Z2053,Z2053⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7639 u44 44),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4452,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,(R Z5384 u114 114),Z1447,Z1447⟩,⟨Z2269,(R Z6670 u119 119),Z2269,Z2269⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u12 12),(R Z4503 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1510 62),Z5433,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2342 u125 125),Z6833,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z971,(R Z4909 u100 100),Z971,Z971⟩,⟨Z1726,(R Z5595 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z7064 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4159,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1108,(R Z5090 u100 100),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5838 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u116 116) u119 119) u128 128),(R Z7387 u119 119),(R (R (R Z2925 u116 116) u119 119) u128 128),(R (R (R Z2925 u116 116) u119 119) u128 128)⟩⟩,⟨⟨Z624,(R Z4324 u100 100),Z624,Z624⟩,⟨(R u121 Z1270 121),(R Z5262 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6299,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7776,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z804,Z4564,Z804,Z804⟩,⟨Z1581,Z5457,Z1581,Z1581⟩,⟨Z2401,Z6889,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z987 28),Z4945,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1788,(R Z5640 u114 114),Z1788,Z1788⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7159 u44 44),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u76 Z469 76),Z4203,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1143 7),(R Z5129 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,Z6007,Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z7495,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z655,Z4383,Z655,Z655⟩,⟨(R (R Z1340 u92 92) u94 94),Z5330,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6390,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z875,(R Z4627 u114 114),Z875,Z875⟩,⟨Z1614,(R Z5495 u114 114),Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z6931 u119 119),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4072,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1032,(R Z4973 u114 114),Z1032,Z1032⟩,⟨(R u52 Z1830 52),(R Z5672 u100 100),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2735,Z7242,Z2735,Z2735⟩⟩,⟨⟨(R Z518 u12 12),Z4239,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1203,Z5195,Z1203,Z1203⟩,⟨(R u71 Z2012 71),Z6082,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7599,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4428,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1390 u92 92),(R Z5354 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,Z3472⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z915 u114 114),(R Z4675 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1692 65),(R Z5560 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R Z6981 u119 119),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1075,(R Z4995 u100 100),Z1075,Z1075⟩,⟨Z1903,(R (R Z5695 u100 100) u114 114),Z1903,Z1903⟩,⟨(R u126 Z2813 126),Z7326,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4286,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1226,(R Z5235 u100 100),Z1226,Z1226⟩,⟨Z2059,Z6174,Z2059,Z2059⟩,⟨Z3320,Z7667,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z736 71),Z4460,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1461,Z5393,Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6691 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),Z4524,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u62 Z1518 62),Z5438,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2347 u125 125),Z6857,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z272,Z3825,Z272,Z272⟩,⟨(R u28 Z975 28),Z4924,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5611 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1115,(R Z5103 u100 100),Z1115,Z1115⟩,⟨Z1952,(R Z5857 u114 114),Z1952,Z1952⟩,⟨(R (R Z2930 u116 116) u128 128),Z7417,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4342,Z632,Z632⟩,⟨(R u121 Z1280 121),Z5314,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6327,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,(R Z7786 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4572,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1588 127),Z5469,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2408,Z6901,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z308 7),Z3878,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z999,Z4949,Z999,Z999⟩,⟨Z1808,(R Z5656 u100 100),Z1808,Z1808⟩,⟨(R u60 (R u52 Z2671 52) 60),Z7175,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩⟩,⟨⟨(R u76 Z478 76),Z4211,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u7 Z1149 7),(R Z5134 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,(R Z6026 u119 119),Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7509,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z664,Z4396,Z664,Z664⟩,⟨(R u28 Z1346 28),(R Z5340 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2183,Z6427,Z2183,Z2183⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z887,Z4636,Z887,Z887⟩,⟨Z1640,(R Z5521 u100 100),Z1640,Z1640⟩,⟨Z2454,Z6947,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨Z1871,(R Z5677 u100 100),Z1871,Z1871⟩,⟨(R Z2744 u54 54),Z7267,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u76 Z525 76),Z4256,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1210,Z5201,Z1210,Z1210⟩,⟨Z2030,(R Z6098 u119 119),Z2030,Z2030⟩,⟨(R u126 Z3205 126),Z7612,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4440,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1396 28),(R Z5358 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2230,(R Z6626 u119 119),Z2230,Z2230⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R Z4682 u114 114),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5573 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),(R Z7005 u44 44),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4128,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R Z5042 u114 114),Z1079,Z1079⟩,⟨Z1911,Z5714,Z1911,Z1911⟩,⟨Z2829,Z7336,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z594 76),Z4294,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1231,Z5240,Z1231,Z1231⟩,⟨Z2072,Z6214,Z2072,Z2072⟩,⟨Z3325,Z7675,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),(R Z4484 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1471,(R Z5404 u114 114),Z1471,Z1471⟩,⟨(R Z2316 u46 46),Z6742,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R (R Z4491 u100 100) u114 114),Z754,Z754⟩,⟨(R (R Z1495 u94 94) u125 125),Z5418,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2323,(R Z6775 u44 44),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z4699,Z958,Z958⟩,⟨Z1712,(R Z5588 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z7023 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1098 u54 54),(R Z5076 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1922,(R Z5774 u114 114),Z1922,Z1922⟩,⟨(R Z2850 u63 63),Z7364,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨(R u57 Z1239 57),(R Z5248 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,Z6247,Z2080,Z2080⟩,⟨Z3352,(R Z7708 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z4539,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1564,(R Z5445 u100 100),Z1564,Z1564⟩,⟨(R u126 Z2386 126),(R Z6865 u44 44),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨(R u52 Z980 52),Z4938,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5622,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2632,(R Z7114 u44 44),Z2632,Z2632⟩⟩,⟨⟨Z447,Z4176,Z447,Z447⟩,⟨(R Z1126 u94 94),Z5117,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,Z5970,Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R Z7457 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,Z4356,Z647,Z647⟩,⟨(R u28 Z1302 28),Z5319,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3413,(R Z7808 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z4599 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1595 127),Z5481,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2431,Z6917,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z318 71),Z3955,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1019 u116 116),(R Z4960 u114 114),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1817,(R Z5663 u100 100),Z1817,Z1817⟩,⟨(R u52 Z2679 52),Z7190,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z483,Z4223,Z483,Z483⟩,⟨(R u71 Z1169 71),(R Z5151 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7546,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z679,Z4404,Z679,Z679⟩,⟨Z1378,Z5345,Z1378,Z1378⟩,⟨Z2189,Z6471,Z2189,Z2189⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z4654,Z902,Z902⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5526 u100 100) u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6971,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4096,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,Z4986,Z1058,Z1058⟩,⟨Z1894,(R Z5684 u100 100),Z1894,Z1894⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7282 u119 119),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4267 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1219,Z5211,Z1219,Z1219⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7623 u44 44),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4447 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u60 (R u28 Z1409 28) 60),(R Z5367 u114 114),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z4499 u100 100),Z774,Z774⟩,⟨(R u62 Z1504 62),Z5428,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2334,(R Z6814 u44 44),Z2334,Z2334⟩⟩,⟨⟨Z261,Z3806,Z261,Z261⟩,⟨Z968,Z4905,Z968,Z968⟩,⟨Z1720,(R (R Z5592 u100 100) u114 114),Z1720,Z1720⟩,⟨(R u121 Z2544 121),Z7056,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4150,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,Z5085,Z1103,Z1103⟩,⟨Z1928,(R Z5823 u114 114),Z1928,Z1928⟩,⟨(R u52 Z2885 52),Z7383,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z620,Z4318,Z620,Z620⟩,⟨(R u57 Z1254 57),(R Z5253 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z6275,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7720,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),Z4559,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1578 u63 63),(R Z5449 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2393 126),(R Z6873 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u28 Z984 28),Z4942,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1777,Z5633,Z1777,Z1777⟩,⟨(R (R Z2661 u116 116) u119 119),Z7146,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R Z462 u12 12),Z4196,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1135 7),Z5123,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u121 Z2952 121),(R Z7475 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z652,Z4372,Z652,Z652⟩,⟨(R (R Z1336 u92 92) u94 94),Z5323,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2145,Z6378,Z2145,Z2145⟩,⟨Z3422,(R Z7833 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z4612,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨Z2438,Z6925,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R Z4967 u100 100),Z1023,Z1023⟩,⟨(R u52 Z1824 52),(R Z5667 u100 100),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u60 (R u52 Z2684 52) 60),(R Z7223 u44 44),(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩⟩,⟨⟨Z493,(R Z4231 u114 114),Z493,Z493⟩,⟨Z1197,(R Z5180 u114 114),Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z6074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7572,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z691,(R Z4422 u100 100),Z691,Z691⟩,⟨Z1387,Z5349,Z1387,Z1387⟩,⟨(R (R Z2213 u44 44) u59 59),Z6579,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3469⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z912 u114 114),Z4660,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u1 Z1669 1),(R Z5536 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,Z6977,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1072,(R Z4992 u100 100),Z1072,Z1072⟩,⟨Z1899,(R Z5690 u100 100),Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R Z7303 u44 44),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4276,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1223,Z5218,Z1223,Z1223⟩,⟨Z2054,(R Z6154 u44 44),Z2054,Z2054⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4455,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1450,Z5386,Z1450,Z1450⟩,⟨(R u76 Z2272 76),(R Z6674 u44 44),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4504 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u62 Z1513 62),Z5435,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2344 u125 125),Z6850,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨(R u28 Z972 28),(R Z4915 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1729,Z5598,Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z7067 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4160,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1109,(R Z5096 u114 114),Z1109,Z1109⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5840 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R Z7394 u44 44) u119 119),(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩⟩,⟨⟨Z625,Z4328,Z625,Z625⟩,⟨(R u121 Z1271 121),(R Z5271 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6318,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z808,(R Z4567 u114 114),Z808,Z808⟩,⟨Z1582,(R Z5458 u114 114),Z1582,Z1582⟩,⟨Z2402,Z6892,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 Z989 52),(R Z4946 u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1802,(R Z5653 u100 100),Z1802,Z1802⟩,⟨(R Z2665 u119 119),Z7160,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u76 Z470 76),Z4204,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1145 7),(R Z5130 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨(R u121 Z2957 121),Z7506,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4391,Z657,Z657⟩,⟨Z1341,Z5332,Z1341,Z1341⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6398 u119 119),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z879,(R Z4628 u114 114),Z879,Z879⟩,⟨Z1620,(R Z5496 u114 114),Z1620,Z1620⟩,⟨(R u127 Z2444 127),Z6934,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4076 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,Z4975,Z1044,Z1044⟩,⟨Z1831,(R (R Z5674 u100 100) u114 114),Z1831,Z1831⟩,⟨(R Z2740 u54 54),Z7259,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u76 Z520 76),Z4240,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1205,(R Z5196 u100 100),Z1205,Z1205⟩,⟨(R u71 Z2016 71),(R Z6086 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3183 62),(R Z7601 u44 44),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z701 u94 94),Z4432,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1391 u92 92),(R Z5355 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2223,(R Z6614 u44 44),Z2223,Z2223⟩,Z3473⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3741,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z916 u114 114),(R Z4676 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6986,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,(R (R Z4996 u100 100) u114 114),Z1076,Z1076⟩,⟨Z1905,(R Z5698 u100 100),Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R Z7328 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4288,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1227,Z5236,Z1227,Z1227⟩,⟨Z2064,Z6178,Z2064,Z2064⟩,⟨Z3321,Z7668,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z739 71),(R Z4472 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1464,(R Z5397 u114 114),Z1464,Z1464⟩,⟨Z2295,(R (R Z6699 u44 44) u119 119),Z2295,Z2295⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4528,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u62 Z1519 62),Z5439,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2377 126),Z6858,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z976,(R Z4925 u100 100),Z976,Z976⟩,⟨(R Z1760 u100 100),Z5612,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,(R Z7081 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1118,(R Z5109 u114 114),Z1118,Z1118⟩,⟨Z1953,(R Z5939 u44 44),Z1953,Z1953⟩,⟨(R u57 Z2943 57),Z7428,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z635,Z4344,Z635,Z635⟩,⟨Z1282,(R Z5315 u100 100),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6330,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z7798,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1589 127),Z5470,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2412,Z6905,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1002,Z4952,Z1002,Z1002⟩,⟨(R Z1813 u100 100),(R (R Z5657 u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2672 52),Z7176,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u76 Z479 76),Z4212,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1158 71),(R Z5135 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z7516,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4398 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1347 28),Z5341,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2185,(R Z6435 u44 44),Z2185,Z2185⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z888,Z4640,Z888,Z888⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5522 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2463,Z6953,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1050,Z4982,Z1050,Z1050⟩,⟨Z1876,(R Z5680 u100 100),Z1876,Z1876⟩,⟨Z2755,Z7272,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z526 76),Z4260,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1212,(R Z5202 u114 114),Z1212,Z1212⟩,⟨Z2032,Z6102,Z2032,Z2032⟩,⟨(R u126 Z3207 126),Z7618,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4442,Z705,Z705⟩,⟨(R u60 (R u28 Z1398 28) 60),(R Z5359 u100 100),(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨Z2233,Z6634,Z2233,Z2233⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R Z4683 u114 114),Z942,Z942⟩,⟨(R u65 Z1701 65),(R Z5574 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z7010,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,(R Z5044 u114 114),Z1082,Z1082⟩,⟨Z1914,(R Z5738 u114 114),Z1914,Z1914⟩,⟨Z2831,Z7337,Z2831,Z2831⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4295,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1232,(R Z5241 u114 114),Z1232,Z1232⟩,⟨Z2076,(R Z6218 u44 44),Z2076,Z2076⟩,⟨Z3326,(R Z7677 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R Z4487 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1472,(R Z5405 u114 114),Z1472,Z1472⟩,⟨(R Z2318 u46 46),Z6758,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R Z4492 u100 100) u114 114),Z758,Z758⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5419 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2325,Z6787,Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z964,Z4700,Z964,Z964⟩,⟨Z1714,(R Z5589 u100 100),Z1714,Z1714⟩,⟨(R u57 Z2518 57),(R Z7026 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4142 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1100 u54 54),Z5081,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1923,(R Z5776 u114 114),Z1923,Z1923⟩,⟨(R Z2851 u63 63),(R Z7366 u44 44),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z602,Z4303,Z602,Z602⟩,⟨(R u57 Z1242 57),(R Z5249 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u100 100),Z6262,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,Z7712,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z4540,Z798,Z798⟩,⟨Z1565,(R Z5446 u100 100),Z1565,Z1565⟩,⟨(R u126 Z2388 126),Z6869,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z293,Z3841,Z293,Z293⟩,⟨(R u28 Z981 28),Z4939,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1765,(R Z5626 u114 114),Z1765,Z1765⟩,⟨Z2655,Z7122,Z2655,Z2655⟩⟩,⟨⟨Z458,Z4180,Z458,Z458⟩,⟨(R Z1127 u94 94),Z5120,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u59 59),Z7462,(R (R (R u57 Z2948 57) u58 58) u59 59),(R (R (R u57 Z2948 57) u58 58) u59 59)⟩⟩,⟨⟨Z649,Z4358,Z649,Z649⟩,⟨Z1305,Z5320,Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7818,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4600 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1597 127),(R Z5482 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2433 127),Z6919,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4962,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1819,(R Z5664 u100 100),Z1819,Z1819⟩,⟨(R u60 (R u52 Z2680 52) 60),Z7196,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩⟩,⟨⟨Z485,Z4224,Z485,Z485⟩,⟨(R u71 Z1172 71),(R Z5159 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7552,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z680,Z4407,Z680,Z680⟩,⟨Z1379,(R Z5346 u114 114),Z1379,Z1379⟩,⟨Z2207,Z6510,Z2207,Z2207⟩,Z3455⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z904,Z4655,Z904,Z904⟩,⟨Z1659,(R Z5527 u100 100),Z1659,Z1659⟩,⟨Z2482,Z6974,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z337 7),(R Z4099 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1064,Z4987,Z1064,Z1064⟩,⟨Z1896,(R (R Z5687 u100 100) u114 114),Z1896,Z1896⟩,⟨(R Z2770 u125 125),Z7295,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4268 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1220,Z5212,Z1220,Z1220⟩,⟨Z2042,Z6146,Z2042,Z2042⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7635,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4448 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u60 (R u28 Z1412 28) 60),(R Z5376 u114 114),(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z2240,(R Z6659 u44 44),Z2240,Z2240⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R Z4500 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1507 62),(R Z5431 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z6823,Z2336,Z2336⟩⟩,⟨⟨Z264,Z3808,Z264,Z264⟩,⟨Z969,Z4906,Z969,Z969⟩,⟨Z1723,(R Z5593 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4152,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5088,Z1105,Z1105⟩,⟨Z1931,(R Z5824 u114 114),Z1931,Z1931⟩,⟨Z2888,(R Z7384 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z621,Z4320,Z621,Z621⟩,⟨(R u121 Z1265 121),(R Z5254 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6279 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z7722 u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z802 76),Z4560,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1579 u63 63),(R Z5450 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2394 126),(R Z6874 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z297,Z3868,Z297,Z297⟩,⟨(R u52 (R u28 Z985 28) 52),Z4943,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1782,(R Z5638 u114 114),Z1782,Z1782⟩,⟨(R (R Z2662 u116 116) u119 119),Z7152,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R Z464 u12 12),Z4199,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5127 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z7476,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,(R Z4376 u100 100),Z653,Z653⟩,⟨(R (R Z1337 u92 92) u94 94),Z5324,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6382,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3424,(R Z7837 u44 44),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4623,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1611 28),Z5491,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u127 Z2439 127),Z6926,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1025,Z4969,Z1025,Z1025⟩,⟨Z1825,(R Z5668 u100 100),Z1825,Z1825⟩,⟨(R u60 (R u52 Z2686 52) 60),Z7232,(R u60 (R u52 Z2686 52) 60),(R u60 (R u52 Z2686 52) 60)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4232 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1198,Z5184,Z1198,Z1198⟩,⟨(R u71 Z2007 71),Z6078,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7574 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z693,(R Z4423 u100 100),Z693,Z693⟩,⟨(R Z1388 u92 92),(R Z5352 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,Z3470⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,⟨(R Z913 u114 114),Z4662,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1680,Z5547,Z1680,Z1680⟩,⟨Z2491,(R Z6978 u44 44),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1073,(R Z4993 u100 100),Z1073,Z1073⟩,⟨Z1900,(R (R Z5693 u100 100) u114 114),Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z7308,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4280,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1224,(R Z5223 u100 100),Z1224,Z1224⟩,⟨Z2055,(R Z6155 u44 44),Z2055,Z2055⟩,⟨Z3318,Z7661,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4456,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1453,Z5390,Z1453,Z1453⟩,⟨(R u76 Z2275 76),(R Z6675 u44 44),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4516,Z787,Z787⟩,⟨(R u62 Z1515 62),Z5436,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2345 u125 125),(R Z6852 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z973,Z4917,Z973,Z973⟩,⟨Z1735,(R Z5602 u114 114),Z1735,Z1735⟩,⟨(R u52 Z2563 52),Z7070,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4162,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1112,Z5098,Z1112,Z1112⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5853 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7399,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨Z628,Z4332,Z628,Z628⟩,⟨(R u121 Z1274 121),(R Z5298 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),Z6323,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,(R Z7783 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R Z4568 u114 114),Z811,Z811⟩,⟨(R u127 Z1583 127),Z5460,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2403,Z6895,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z305 7),Z3876,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z4947,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1803,(R Z5654 u100 100),Z1803,Z1803⟩,⟨(R u60 (R u52 Z2668 52) 60),(R Z7162 u119 119),(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩⟩,⟨⟨Z472,(R Z4207 u100 100),Z472,Z472⟩,⟨(R u7 Z1146 7),(R (R Z5132 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,(R Z6014 u44 44),Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7507,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z658,Z4392,Z658,Z658⟩,⟨(R u28 Z1343 28),(R Z5334 u114 114),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2173,Z6422,Z2173,Z2173⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4631,Z882,Z882⟩,⟨(R u28 Z1623 28),Z5500,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u127 Z2446 127),Z6937,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4080,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R Z4979 u100 100),Z1046,Z1046⟩,⟨(R u52 Z1834 52),(R Z5675 u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2741 u54 54),(R Z7261 u44 44),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u76 Z522 76),Z4243,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1207,Z5197,Z1207,Z1207⟩,⟨(R u71 Z2018 71),(R Z6087 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7606,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4436,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1392 u92 92),(R Z5356 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2224,(R Z6615 u44 44),Z2224,Z2224⟩,Z3488⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3756,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z917,(R Z4679 u114 114),Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5566 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),(R Z6988 u44 44),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4124,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z4997 u100 100),Z1077,Z1077⟩,⟨Z1908,(R Z5699 u100 100),Z1908,Z1908⟩,⟨(R Z2821 u114 114),Z7332,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4291 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1228,Z5237,Z1228,Z1228⟩,⟨Z2070,Z6202,Z2070,Z2070⟩,⟨Z3322,Z7673,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),(R Z4475 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1469,Z5399,Z1469,Z1469⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,(R Z4531 u114 114),Z794,Z794⟩,⟨(R u62 Z1520 62),Z5440,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),(R Z6859 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z287,Z3833,Z287,Z287⟩,⟨(R u52 Z977 52),(R Z4931 u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5613,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 Z2619 52),Z7089,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1121,Z5111,Z1121,Z1121⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z7438,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z641,(R Z4346 u114 114),Z641,Z641⟩,⟨Z1288,Z5316,Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z6334 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R Z7799 u44 44),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4580,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,Z5474,Z1591,Z1591⟩,⟨Z2428,Z6909,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1008,Z4953,Z1008,Z1008⟩,⟨(R Z1814 u100 100),(R Z5658 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u60 (R u52 Z2674 52) 60),Z7182,(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩⟩,⟨⟨(R u76 Z480 76),Z4215,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1161 71),Z5138,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6038,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7518 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4399 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1349 28),Z5342,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2186,(R Z6446 u119 119),Z2186,Z2186⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,(R Z4650 u114 114),Z892,Z892⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5523 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6955 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4091,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1051,Z4983,Z1051,Z1051⟩,⟨Z1879,(R (R Z5681 u100 100) u114 114),Z1879,Z1879⟩,⟨Z2764,Z7278,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z529 76),Z4262,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1213,Z5204,Z1213,Z1213⟩,⟨Z2033,Z6106,Z2033,Z2033⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7619 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4443,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u60 (R u28 Z1401 28) 60),(R Z5360 u100 100),(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,⟨Z2236,(R Z6638 u44 44),Z2236,Z2236⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3761,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R Z4684 u114 114),Z943,Z943⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),(R Z7012 u44 44),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4132,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1084,(R Z5067 u114 114),Z1084,Z1084⟩,⟨Z1919,(R Z5740 u114 114),Z1919,Z1919⟩,⟨(R Z2847 u63 63),Z7338,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4296,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1233,Z5243,Z1233,Z1233⟩,⟨(R Z2077 u100 100),(R Z6219 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3331,Z7699,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z748 71),(R Z4488 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1473,Z5408,Z1473,Z1473⟩,⟨(R Z2319 u46 46),(R Z6760 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33762 ok33762)
