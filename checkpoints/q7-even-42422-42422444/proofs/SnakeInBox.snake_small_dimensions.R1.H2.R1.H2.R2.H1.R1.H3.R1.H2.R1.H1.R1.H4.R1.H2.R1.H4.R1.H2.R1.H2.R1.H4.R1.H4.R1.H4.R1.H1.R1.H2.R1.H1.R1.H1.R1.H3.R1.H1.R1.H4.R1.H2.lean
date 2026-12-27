import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 7010555458514021908492) (lf 90117)) (node (lf 12953264273) (lf 83570400264216) (lf 12953264273) (lf 12953264273)) (node (lf 7047159889) (lf 981883680853491756) (lf 7047159889) (lf 7047159889)) (node (lf 9076870068535266164902) (lf 1116998268758081600) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 12886040640) (lf 7674728322658879438870) (lf 352267)) (node (lf 11068316686594672508940) (lf 83570400772120) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107586579) (lf 1117015860944044076) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 981902373625217110) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 98964502642699) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 34638307581975) (lf 864776897476165660) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 981883682330198068) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 972881981371777086) (lf 3227927) (lf 3227927))) (node (node (lf 10268893321) (lf 119853881704459) (lf 7969930297422576746566) (lf 10268893321)) (node (lf 106115691372719) (lf 123157785346106) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973726) (lf 1035927976967716918) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342667) (lf 7969849198544423469064) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 10201686040) (lf 8781695091172493295628) (lf 1138823)) (node (lf 11476967587) (lf 8486322012608304431128) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 100064014286892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176132714901618730) (lf 117656200593484) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647185) (lf 1138800) (lf 8781623039076013375510) (lf 647185)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 8264961099116549947444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 117656200806486) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 102263642112058) (lf 8191291210914331230250) (lf 117108525670547)) (node (lf 8120623157) (lf 1035913683316555804) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043033) (lf 1116991672091082804) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260709) (lf 7305577260705321746440) (lf 3260709) (lf 3260709))) (node (node (lf 120409073885339) (lf 123154363039840) (lf 8560262142076933308496) (lf 120409073885339)) (node (lf 12953567408) (lf 14227767372) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 954865384040333370) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 8560199052099731406856) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 1116976279532273688) (lf 7674728321559367811092) (lf 1409392645)) (node (lf 1368103) (lf 981868287690899480) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1116998268757737516) (lf 7449731147) (lf 7449731147)) (node (lf 16040706222) (lf 136347495776332) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302663) (lf 119852807585803) (lf 8560054952304818077732) (lf 1302663)) (node (lf 105564995960976) (lf 6715425576528734748700) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 8265006135112823734324) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975227999) (lf 1117012562812010586) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7822230220957885309060) (lf 123154631229516) (lf 8560226095687728234544) (lf 7822230220957885309060)) (node (lf 94905178115550791936065562) (lf 917548) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 954863182198439990) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309873) (lf 6272631650169745866760) (lf 3309873) (lf 3309873))) (node (node (lf 10537361549) (lf 6641530511643681980440) (lf 10537361549) (lf 10537361549)) (node (lf 5704884293) (lf 123159664394326) (lf 5704884293) (lf 5704884293)) (node (lf 1908901) (lf 1035933474257207360) (lf 1908901) (lf 1908901)) (node (lf 3359079) (lf 6493920523659648335884) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1116978478555529244) (lf 7453232285785140805654) (lf 188423)) (node (lf 58827831894059) (lf 8486466127796380549144) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223437) (lf 1117009263874179116) (lf 6510223437) (lf 6510223437)) (node (lf 974931) (lf 981901275455766612) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 98961147199499) (lf 7231979452087373643814) (lf 11879456909)) (node (lf 1482805) (lf 8486322014807327686684) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 8265096207105371308084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 136347495825514) (lf 3227913) (lf 3227913))) (node (node (lf 7895918115861830975622) (lf 1117009264881107028) (lf 8560226103384309628990) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 102266795671606) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701903) (lf 954863185017077814) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408193) (lf 8191102041038283653128) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (node (lf 5436399685) (lf 15033417824) (lf 5436399685) (lf 5436399685)) (node (lf 128108608643239) (lf 9150548936441364922432) (lf 128108608643239) (lf 128108608643239)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 7969849200743446724620) (lf 155659)) (node (lf 1008893188419813520) (lf 7896017195049270280216) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12101532535098593296452) (lf 98963563118636) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584161895) (lf 1116998269160849472) (lf 7584161895) (lf 7584161895))) (node (node (lf 1400971) (lf 14227767307) (lf 7674737329858134196246) (lf 1400971)) (node (lf 3288719399) (lf 83571340345368) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 126452293746732) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 8486511197877514797142) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7010555475006696325162) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 85769021128732) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1008905279691817012) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 5460866824533992112136) (lf 3408153) (lf 3408153))) (node (node (lf 14563877013) (lf 1117012563415990362) (lf 8191327255104513048646) (lf 14563877013)) (node (lf 7084410014100092207262) (lf 136351925076026) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 1116992771199991862) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 7453367386077380771848) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 837753102634795032) (lf 7674521155976508391444) (lf 1204363)) (node (lf 12013854883) (lf 819738703521300504) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1035930175722176556) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 119854284357708) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 1106046) (lf 8191210137324945391642) (lf 385055)) (node (lf 12819226791) (lf 10470015004) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 819754096684089396) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147481) (lf 1008926170815397978) (lf 8121147481) (lf 8121147481))) (node (node (lf 99516071190661) (lf 981890281211904064) (lf 8560289142783976652842) (lf 99516071190661)) (node (lf 4362510361) (lf 1116978477951549468) (lf 4362510361) (lf 4362510361)) (node (lf 136904298930329) (lf 8264979114614571089974) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227943) (lf 6272568599774962565128) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 9329049706) (lf 8781695128555888640080) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 917580) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 963872583295090746) (lf 1892579) (lf 1892579)) (node (lf 3440987) (lf 8781587002582412951560) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 7674755343157132083220) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 83570400526360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448523) (lf 119852807847980) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 136347898544204) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 7113900043) (lf 7969786163542802956324) (lf 1695903)) (node (lf 3691421747) (lf 7822230220953321111580) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 9150449850652492824628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902398014) (lf 1035951068054077536) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832447000599) (lf 9060614220) (lf 8781650074967428808752) (lf 47832447000599)) (node (lf 104466155454634) (lf 102266661453876) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489244874) (lf 1035927976699068470) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227961) (lf 7453223270889304653832) (lf 3227961) (lf 3227961))) (node (node (lf 2080595991) (lf 7895909108658213191704) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 136353804124246) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 7896161332227578953792) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 7453151215494289850380) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 1138732) (lf 6494019608349008805910) (lf 1237127)) (node (lf 102816082649251) (lf 963853891597418520) (lf 102816082649251) (lf 102816082649251)) (node (lf 7583965201) (lf 117654858416172) (lf 7583965201) (lf 7583965201)) (node (lf 811059) (lf 1008922873220038740) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 981883683873701940) (lf 8191210143922015158310) (lf 14026940553)) (node (lf 99517816152213) (lf 819740902544556060) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 9150539922645040398388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 666609718516678668) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 8191246189211708604484) (lf 1253401)) (node (lf 35738356244535) (lf 117659958689846) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 9150548930943806783542) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 7231889363602151653384) (lf 3342661) (lf 3342661))) (node (node (lf 10671595673) (lf 10201415704) (lf 10671595673) (lf 10671595673)) (node (lf 5973352519) (lf 15436071014) (lf 5973352519) (lf 5973352519)) (node (lf 128108608413863) (lf 981890278997311552) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424627) (lf 7674584201973245181964) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 7674737324360576057356) (lf 548883)) (node (lf 1008911880117485712) (lf 9150395792063801491480) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 58829979639883) (lf 864791188308672556) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644907238) (lf 116555346772044) (lf 16644907238) (lf 16644907238))) (node (node (lf 42334217805837) (lf 14630871130) (lf 7674755344256643710998) (lf 42334217805837)) (node (lf 4228243499) (lf 100066027552796) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 136347495825452) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1008923972731666518) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 864793392365174842) (lf 8560081977201117233194) (lf 46731190542357)) (node (lf 855784546461073558) (lf 954848890426392604) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 1035926877456089140) (lf 6510288921) (lf 6510288921)) (node (lf 3293467) (lf 7231754255613330292744) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 7969930299621600002122) (lf 1269787)) (node (lf 864796144030826654) (lf 117660629778496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 7896071256936496496698) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375445) (lf 8560172030501967134728) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 963853892201398296) (lf 8781343814799604269076) (lf 1597587)) (node (lf 8338730055520019054755) (lf 7822284261949826400280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 102263037575212) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438291503) (lf 123152416637004) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 102258474057739) (lf 8191327230915257237530) (lf 1187979)) (node (lf 62126769446957) (lf 864776894657429532) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 8486340042399976734772) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712122584) (lf 1035947768579670106) (lf 16712122584) (lf 16712122584))) (node (node (lf 117108525670533) (lf 105560230330379) (lf 8560145030894435418160) (lf 117108525670533)) (node (lf 1405158271735988248) (lf 12885426220) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1117015867454570648) (lf 9150422830154240180278) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195179) (lf 7453160220494521352200) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 8456585227) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 119860995244116) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1116994970223198266) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8560289124092278980616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 864776899422322716) (lf 6272586621870053474326) (lf 10000375941)) (node (lf 127005875364007) (lf 8043735262827291246616) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 7516815404) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138928) (lf 963886875604074580) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1140957193) (lf 9060728876) (lf 7674737337554715590692) (lf 1140957193)) (node (lf 12550840499) (lf 810733701947621404) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1008905279020564532) (lf 135804653084887) (lf 135804653084887)) (node (lf 3252619) (lf 1117015860944175200) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 8456339467) (lf 7969876249829001691198) (lf 84023517546408279848181766)) (node (lf 855786745484361882) (lf 117659824472116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 100064014467126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391803) (lf 8781388844198808289288) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 702645113209454616) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 14630600794) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 954868681233039424) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260783) (lf 8559955859918876213260) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9739988966106397196292) (lf 12214919222) (lf 7231979443291280621590) (lf 9739988966106397196292)) (node (lf 102266058326154) (lf 9150566928849641881624) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027440272) (lf 1035947767908483116) (lf 14027440272) (lf 14027440272)) (node (lf 2023603) (lf 1035944470984310868) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1035926879402246196) (lf 7969876236634862157862) (lf 1204243)) (node (lf 12148048020) (lf 837755299711893532) (lf 12148048020) (lf 12148048020)) (node (lf 5973401685) (lf 8486466143189543338036) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 936825696562053132) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 117656804786262) (lf 8560199085085080240196) (lf 48929945346057)) (node (lf 69823216705591) (lf 12214681654) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 981884781439172662) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260743) (lf 7010555456314998652936) (lf 3260743) (lf 3260743))) (node (node (lf 15100797081) (lf 810731499300421656) (lf 15100797081) (lf 15100797081)) (node (lf 5973270537) (lf 16643981424) (lf 5973270537) (lf 5973270537)) (node (lf 135805726941383) (lf 8486511185782886891584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408249) (lf 7231871351402665394188) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 8191291194421656813580) (lf 1138821)) (node (lf 2886000675) (lf 819738700165857304) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 1008906378532012076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355992209000575549514) (lf 1008923970718318668) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 85771571798154) (lf 15436177510) (lf 8560226081394077073430) (lf 85771571798154)) (node (lf 7449600047) (lf 116558702215196) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 7084369478396991160372) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 117655261233238) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 102261695397899) (lf 7674728333653995716650) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 8486466129995403804700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043093) (lf 1116991671688314932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473693) (lf 8190984947447971807240) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044039) (lf 8560262138778398425162) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 12885770304) (lf 4362592305) (lf 4362592305)) (node (lf 15101321433) (lf 9150449853951027707962) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 8191246156226359771144) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 7674611227969055965204) (lf 872488965)) (node (lf 1315079680977813508) (lf 9150449835259330035736) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6376005711) (lf 1008911876090232876) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 126450951569484) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695889) (lf 9060319276) (lf 7010528450110397169700) (lf 1695889)) (node (lf 11216124835161333678096) (lf 85769020866588) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775721031) (lf 837768495193604148) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007723) (lf 1117012562409242714) (lf 1007723) (lf 1007723))) (node (node (lf 7822122132367603810436) (lf 105562176995392) (lf 7969885249331675054128) (lf 7822122132367603810436)) (node (lf 1531963) (lf 14630469676) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 8486367065097252634678) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 8559964864919107715080) (lf 3522861) (lf 3522861))) (node (node (lf 1279055281468424204) (lf 136348502573176) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14161633475) (lf 14227996756) (lf 14161633475) (lf 14161633475)) (node (lf 1859781) (lf 954868679756578880) (lf 1859781) (lf 1859781)) (node (lf 3473761) (lf 5682263784414951669772) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 6493992586751244533782) (lf 13221666949)) (node (lf 1035927981531652230) (lf 9150539907251877609496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1008922871206674476) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 8486484175180238897236) (lf 958563) (lf 958563))) (node (node (lf 5435957257) (lf 837768495797583924) (lf 8191291207615796346916) (lf 5435957257)) (node (lf 12282388643) (lf 7084369465202851627036) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1116991671688069172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 126452293779558) (lf 3514795) (lf 3514795))) (node (node (lf 100615985504407) (lf 1008922873824018516) (lf 7969885257028256448574) (lf 100615985504407)) (node (lf 4094124061) (lf 12080463924) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034719) (lf 8486457137089800208438) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277119) (lf 7305658325498614562824) (lf 3277119) (lf 3277119))) (node (node (lf 1564831) (lf 102264782405656) (lf 1564831) (lf 1564831)) (node (lf 1035941177349128326) (lf 126458870415456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 8043744292016778559552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375473) (lf 6493929530858903093260) (lf 3375473) (lf 3375473)))) (node (node (node (lf 83572078723204) (lf 12482723851) (lf 8191210135125922136086) (lf 83572078723204)) (node (lf 24741897609229) (lf 1008889886931681304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 119855223881772) (lf 1728595) (lf 1728595)) (node (lf 135255098540210) (lf 1117009263874408532) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403094675) (lf 98965375549492) (lf 8191246172719034187814) (lf 10403094675)) (node (lf 4228309031) (lf 864776895462899740) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 963869284760207412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 936845487771353136) (lf 3178773) (lf 3178773))) (node (node (lf 5972893705) (lf 117656200593419) (lf 8781587035567761784900) (lf 5972893705)) (node (lf 96114251522628260181950494) (lf 105565599039546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099727) (lf 1008906379203444790) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457353) (lf 8191147077034557440008) (lf 3457353) (lf 3457353))) (node (node (lf 15100780697) (lf 963853888912719896) (lf 15100780697) (lf 15100780697)) (node (lf 5436383241) (lf 837768490630152236) (lf 5436383241) (lf 5436383241)) (node (lf 9076870068535266394310) (lf 1008911878103760960) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506553) (lf 7453250294686092181516) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 7674638245168773726220) (lf 155653)) (node (lf 15101075609) (lf 1116976278525018136) (lf 15101075609) (lf 15101075609)) (node (lf 5973352457) (lf 1008905279020367916) (lf 5973352457) (lf 5973352457)) (node (lf 9076870067985174806694) (lf 105561572851776) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 1105996) (lf 7969876227838769135638) (lf 614411)) (node (lf 11068316686594672459788) (lf 1116976278525526040) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14430150867) (lf 123153758814252) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 981902374027870294) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 864791193073483830) (lf 8191327237512327004198) (lf 14161207443)) (node (lf 105015642841255) (lf 864776897878818844) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 9150566944242804670516) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 936856482887630916) (lf 3277079) (lf 3277079))) (node (node (lf 14563877015) (lf 119856096428122) (lf 8191291226307494019142) (lf 14563877015)) (node (lf 106115691372703) (lf 126456320278586) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 1035927978309894198) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375437) (lf 8560145008904202862600) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 810731504870522904) (lf 6124994653782087483412) (lf 1204359)) (node (lf 12013838499) (lf 819738702179123224) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 864793387331960876) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1008926169741606988) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 16644104312) (lf 8781650060673777647638) (lf 253963)) (node (lf 11745452199) (lf 10469851164) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 8486322028001467220020) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1117028512710705334) (lf 1117010363788755030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117110136283283) (lf 105562445021248) (lf 8560226092389193351210) (lf 117110136283283)) (node (lf 4362526745) (lf 85769424027676) (lf 4362526745) (lf 4362526745)) (node (lf 136904298930389) (lf 7084387493895012302902) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326245) (lf 7674512142180183867400) (lf 3326245) (lf 3326245))) (node (node (lf 120409073901723) (lf 123154631475296) (lf 8781623070961850581072) (lf 120409073901723)) (node (lf 1597507) (lf 14630469708) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8043744288718243676218) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 7969930263337716285448) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 1116976279800709144) (lf 7674737328758622568468) (lf 2483134469)) (node (lf 56628540203047) (lf 1008889885857775640) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 105561572507692) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 8456585292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 119856096297004) (lf 7010555471708161441828) (lf 1433735)) (node (lf 105564995960976) (lf 6862999529118679597084) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 8486367063997741006900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 1035951066711900256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 9060565068) (lf 8781587024572645507120) (lf 1237015)) (node (lf 105015911276715) (lf 16643981356) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825607806998102042) (lf 963870381587398710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3424565) (lf 6493992579054663139336) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 6715317487938654404632) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918561476612) (lf 126458199326806) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15637979301) (lf 105560633081920) (lf 15637979301) (lf 15637979301)) (node (lf 3424615) (lf 7010429357724455305228) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 1116978478823964700) (lf 7969741119849947774998) (lf 319495)) (node (lf 90067113590792198824411146) (lf 963853890255241240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 116556688949292) (lf 7583965261) (lf 7583965261)) (node (lf 974899) (lf 1008922871877861460) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 98965375254580) (lf 7305766428382346068006) (lf 14026940557)) (node (lf 4094074901) (lf 819740901202378780) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 8486457135990288580660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 8456634474) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 1117009265149542484) (lf 8560262132181328658494) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 105565330604086) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701855) (lf 8043744286519220420662) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506497) (lf 8560036922513145774088) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (node (lf 5973270597) (lf 15435907174) (lf 5973270597) (lf 5973270597)) (node (lf 131407277777095) (lf 963875881829974080) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506545) (lf 8191029985643268849676) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 8560145011103226118156) (lf 286731)) (node (lf 1008911880251736216) (lf 8264952076524132401176) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12101532535097922191368) (lf 1116991671687872556) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 8121032807) (lf 981901273039798348) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 14228217940) (lf 7969885235038023893014) (lf 1663115)) (node (lf 4228259887) (lf 1116976278928293912) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 7517061164) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 1008923971389489238) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 7231916403891613597738) (lf 1220629)) (node (lf 135802505322663) (lf 1116978477548535836) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1008905280094470196) (lf 5973385241) (lf 5973385241)) (node (lf 3195163) (lf 6051162634893771505672) (lf 3195163) (lf 3195163))) (node (node (lf 119307280490633) (lf 1117012563684425818) (lf 8560262136579375169606) (lf 119307280490633)) (node (lf 864796144299327662) (lf 12483280954) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018385) (lf 100064014762038) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 7674728314962298044424) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 864774700399067160) (lf 7969669061156398088212) (lf 1335435)) (node (lf 15235080355) (lf 7084387477402337886232) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 102261695397932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324327) (lf 1117012562409111628) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 1032203) (lf 8191237158922709663770) (lf 647199)) (node (lf 16040452263) (lf 810733698323677212) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 7084387492795500675124) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 9150593986731289870426) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108257235077) (lf 1008911876090232839) (lf 8781650071668893925418) (lf 117108257235077)) (node (lf 8120705077) (lf 12080021548) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570708) (lf 8486340043499488362550) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 7010438362724686807048) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539944263818) (lf 136347495776263) (lf 8781695132953935151192) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 16643981388) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 981886981804605498) (lf 1859779) (lf 1859779)) (node (lf 3473755) (lf 8191327221019652587528) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 8191291198819703324692) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 1116976278525280280) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448519) (lf 123151745384492) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 8043744303011894837332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 9060614188) (lf 8560081973902582349860) (lf 1695919)) (node (lf 3959857203) (lf 8043591149838238384156) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 864790092957876276) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 123152819372128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84022336846697872777953286) (lf 7516815371) (lf 8781695110963702595632) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 105565196386356) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244826) (lf 100062672289846) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277113) (lf 7674584199774221926408) (lf 3277113) (lf 3277113))) (node (node (lf 4228112411) (lf 8486204919017992585240) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 14362329174) (lf 1630279) (lf 1630279)) (node (lf 61029942616163) (lf 8043735284817523802176) (lf 61029942616163) (lf 61029942616163)) (node (lf 3441003) (lf 7674512144379207122956) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 12080701492) (lf 7305703369191469744150) (lf 1368199)) (node (lf 837765199679471754) (lf 8265123213309972791320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298487312) (lf 1117010363385823276) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 1035944469642133588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1450129) (lf 981883684142137396) (lf 8781505954281794551846) (lf 1450129)) (node (lf 12148162724) (lf 7084387479601361141788) (lf 12148162724) (lf 12148162724)) (node (lf 9076798001593970114710) (lf 954862085505450036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 666609718919331852) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1008923973604081750) (lf 8560181070686570725444) (lf 13745439023113)) (node (lf 69823350956091) (lf 119858981978166) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 963870384271835190) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162439) (lf 7305676339897124077576) (lf 3162439) (lf 3162439))) (node (node (lf 12953313437) (lf 10201464856) (lf 12953313437) (lf 12953313437)) (node (lf 7047094343) (lf 917610) (lf 7047094343) (lf 7047094343)) (node (lf 131407143526599) (lf 981890279399964736) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506547) (lf 7969732107153134878732) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 7969885229540465754124) (lf 548899)) (node (lf 1335331) (lf 810731504266543128) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 100060658843692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1117009263874179148) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 7969903249436533407766) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 102265050841116) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 8456634412) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 1035945569153761366) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 963872583899070522) (lf 7969849217236121141290) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 9150539909450900865052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769369) (lf 1035926877858742324) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326235) (lf 7305541231908302716936) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 123154362876000) (lf 8191291228506517274698) (lf 50031738724379)) (node (lf 860289795624386718) (lf 119859653066816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 8265006138411358617658) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391829) (lf 8781532959386884407304) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 963853892469833752) (lf 6493992585651732906004) (lf 1597603)) (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 105558217064492) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 123152819290188) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 102263909990444) (lf 8560262112390119358490) (lf 1187975)) (node (lf 62125695672337) (lf 954848888547016732) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 837768493851426868) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708339416) (lf 9150621008329054142554) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117110136348821) (lf 105562445267008) (lf 7305793455477668479024) (lf 117110136348821)) (node (lf 1405189058732671028) (lf 622636) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1117015867454554264) (lf 7822284278442500816950) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244331) (lf 7674521149379438624776) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 9329164394) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 123159530176596) (lf 13624729795) (lf 13624729795)) (node (lf 1908963) (lf 102263037968442) (lf 1908963) (lf 1908963)) (node (lf 3375457) (lf 8781650052977196253192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 864776899690758172) (lf 7010456384819777716246) (lf 11074117765)) (node (lf 819750800901554310) (lf 8486457120597125791768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 136347495530540) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 963886876006727764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473613) (lf 8456077323) (lf 7969885242734605287460) (lf 3288473613)) (node (lf 12148170915) (lf 810733702350274588) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1035926877187440692) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 123153758945376) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279781031942) (lf 9329164364) (lf 8560172060188781084734) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 119858847760436) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 7896161326730020814902) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 6272640657369000624136) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 10200907800) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 14630649946) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365639) (lf 954868681635692608) (lf 61029808365639) (lf 61029808365639)) (node (lf 3285391) (lf 8781316788803793485836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 684626317392527492) (lf 12214255627) (lf 7305766419586253045782) (lf 684626317392527492)) (node (lf 26941055131685) (lf 981868290106933272) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 119853881704492) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 116555749605460) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 98963160465419) (lf 8191237165519779430438) (lf 1543675923)) (node (lf 1499191) (lf 837755300114546716) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 963869283418030132) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 855766400424722454) (lf 3260687) (lf 3260687))) (node (node (lf 5972893719) (lf 1117010364392734806) (lf 7969930296323065118788) (lf 5972893719)) (node (lf 96111964126363120197550110) (lf 12214730806) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 981884781841825846) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293511) (lf 7305703361494888349704) (lf 3293511) (lf 3293511))) (node (node (lf 15101075615) (lf 864774695634173976) (lf 15101075615) (lf 15101075615)) (node (lf 7047012361) (lf 1032304) (lf 7047012361) (lf 7047012361)) (node (lf 135805726941351) (lf 1008911876761583680) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424633) (lf 7674593209172499939340) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 98965106622475) (lf 8560226075896518934540) (lf 1204357)) (node (lf 3422871587) (lf 7822239225953552613400) (lf 3422871587) (lf 3422871587)) (node (lf 113263322349706) (lf 100062672109612) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355992209000575549482) (lf 117654858416204) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 85771370446980) (lf 1138794) (lf 8781587010278994346006) (lf 85771370446980)) (node (lf 11879702699) (lf 117658213859356) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 819754093328646196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 1117010363385987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 102263910383674) (lf 8560172049193664806954) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 963856089278496796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 98964503085108) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490077) (lf 5534689829625983565832) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 8781623067663315697738) (lf 102815008792731)) (node (lf 4362575921) (lf 12885819456) (lf 4362575921) (lf 4362575921)) (node (lf 15101321425) (lf 963872580610654266) (lf 15101321425) (lf 15101321425)) (node (lf 3539285) (lf 8560181037701221892104) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 1008889888743620632) (lf 8781415872393642328084) (lf 1409359877)) (node (lf 12148056227) (lf 864774699795087384) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 1035933474257109036) (lf 7449747535) (lf 7449747535)) (node (lf 16040902862) (lf 126451354222668) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 5100634123) (lf 7231889378995314442276) (lf 1302667)) (node (lf 105564995960976) (lf 85769423519772) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 864790089602433076) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007707) (lf 119855224012890) (lf 1007707) (lf 1007707))) (node (node (lf 7822230220957885309074) (lf 119855827861580) (lf 8191246178216592326704) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 15033172012) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 864791191529979958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 8781325793804024987656) (lf 3178801) (lf 3178801))) (node (node (lf 10478020865789331144716) (lf 136348771008632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235375299) (lf 136353669906516) (lf 15235375299) (lf 15235375299)) (node (lf 1859749) (lf 963875879145537600) (lf 1859749) (lf 1859749)) (node (lf 3490145) (lf 6051198665889813790732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 1035913685262712860) (lf 7674584207470803320854) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 954846692342661144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1035944469373550636) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 981901274113589332) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 837768496066019380) (lf 8781650068370359042084) (lf 5436219409)) (node (lf 12282388627) (lf 7822239228152575868956) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 98964502839348) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 1117019159479058534) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 1008922874092453972) (lf 8560181067388035842110) (lf 118209782161559)) (node (lf 4362575925) (lf 12080513076) (lf 4362575925) (lf 4362575925)) (node (lf 53332690001999) (lf 954863183674900534) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309887) (lf 7453232278088559411208) (lf 3309887) (lf 3309887))) (node (node (lf 1826975) (lf 105563317338136) (lf 1826975) (lf 1826975)) (node (lf 1035945575395639430) (lf 15033253984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798886) (lf 8265105220901695832128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408241) (lf 7010438364923710062604) (lf 3408241) (lf 3408241)))) (node (node (node (lf 83572548509830) (lf 12483387450) (lf 8781505945485701529622) (lf 83572548509830)) (node (lf 26941055082509) (lf 9150593950447406153752) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1035951066443415596) (lf 5839167571) (lf 5839167571)) (node (lf 991349) (lf 116556689178708) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 4228309015) (lf 7822284264148849655836) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 8265123228703135580212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 972874284790382640) (lf 3195157) (lf 3195157))) (node (node (lf 10330573011789929414664) (lf 117657073336406) (lf 8560262135479863541828) (lf 10330573011789929414664)) (node (lf 106115691405495) (lf 12482871354) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099679) (lf 1008906379606097974) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490121) (lf 7231979435594699227144) (lf 3490121) (lf 3490121))) (node (node (lf 12953297041) (lf 981868287690637336) (lf 12953297041) (lf 12953297041)) (node (lf 7047159877) (lf 864790088797028396) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266394278) (lf 1035933474525855808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539321) (lf 7674611223571009454092) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 7969786150348663422988) (lf 286725)) (node (lf 15101075601) (lf 83571339788312) (lf 15101075601) (lf 15101075601)) (node (lf 7047094281) (lf 1035926877187244076) (lf 7047094281) (lf 7047094281)) (node (lf 1908841) (lf 1116998268758130752) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 622603) (lf 8191237156723686408214) (lf 1155211)) (node (lf 1433647) (lf 83571340296216) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 126450951569452) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 9150566962934502342742) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 8560262118987189125158) (lf 12013756563)) (node (lf 105015642841239) (lf 9150449837458353291292) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 981883683269722164) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 972891876573773904) (lf 3293463) (lf 3293463))) (node (node (lf 119307280507017) (lf 119855828041818) (lf 8560226107782356140102) (lf 119307280507017)) (node (lf 105015911309487) (lf 12483117114) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926440472734) (lf 100063075188790) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 8781505937789120135176) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 810731505138958360) (lf 7010438369321756573716) (lf 1335431)) (node (lf 15235063971) (lf 819738702581776408) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 102259682132012) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1035947767908483148) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 16643981323) (lf 8781695096670051434518) (lf 385035)) (node (lf 12819226795) (lf 10469900316) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 819754095744565300) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 8486511200076538052698) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 954868683179196480) (lf 8781587021274110623786) (lf 99516339658901)) (node (lf 8120705079) (lf 1116978477548781596) (lf 8120705079) (lf 8120705079)) (node (lf 123709622493337) (lf 7822257256844736544822) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 7969660047360073564168) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 1117019160485757030) (lf 8560289163674697580624) (lf 120409073868947)) (node (lf 4765294659) (lf 15033172044) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 963872581952913466) (lf 7181459523) (lf 7181459523)) (node (lf 3359067) (lf 8191291192222633558024) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 83571944439832) (lf 7969885233938512265236) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1035911484024651800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 116553870311468) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 136347495825484) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 123154362794028) (lf 7231916400593078714404) (lf 1695879)) (node (lf 12886352016) (lf 7084360458003596869660) (lf 12886352016) (lf 12886352016)) (node (lf 103367511432038939215151126) (lf 864790091615698996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 1035951067114553440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47830433718291) (lf 7114162187) (lf 8560262124484747264048) (lf 47830433718291)) (node (lf 105015911276699) (lf 1032236) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 981884780365316150) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 7231862342004387381256) (lf 3522869) (lf 3522869))) (node (node (lf 86321998758028) (lf 702645109854011416) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295802051) (lf 14362165334) (lf 14295802051) (lf 14295802051)) (node (lf 1613989) (lf 1116998268757835840) (lf 1613989) (lf 1613989)) (node (lf 3457383) (lf 7231790286609372577804) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 85770967695388) (lf 8191102048734865047574) (lf 581639)) (node (lf 90068884478223274941366282) (lf 963853890657894424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 981902372551442476) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 1008922872280514644) (lf 1007699) (lf 1007699))) (node (node (lf 1187977) (lf 954862086109429812) (lf 7453340380972290916390) (lf 1187977)) (node (lf 3557072917) (lf 819740901605031964) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 954862084163272756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 136347898544234) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900678) (lf 116557293273172) (lf 7674737355146901635140) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 12214435894) (lf 4094009373) (lf 4094009373)) (node (lf 52232909938767) (lf 8265105215404137693238) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522881) (lf 8781397851398063046664) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (node (lf 7047012421) (lf 15435956326) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777063) (lf 8265123235300205346880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3539325) (lf 7674728317161321299980) (lf 548875)) (node (lf 1008911880251736208) (lf 8486313005409049673752) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1663051) (lf 98964502642732) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1008922871206674508) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 14362402902) (lf 8191246163922941165590) (lf 1155085)) (node (lf 7449485359) (lf 10469343260) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 136347495776300) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1008923971792142422) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122323) (lf 1116992772206690358) (lf 7674638261661448142890) (lf 46732801122323)) (node (lf 135802505322647) (lf 8486457122796149047324) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 9150593965840568942644) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 6272523563778688778248) (lf 3244315) (lf 3244315))) (node (node (lf 14563877001) (lf 119855828156506) (lf 8781623065464292442182) (lf 14563877001)) (node (lf 864796144299327646) (lf 12885524544) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457315920) (lf 1116992771602710582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539277) (lf 7969876220142187741192) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597579) (lf 864774700667502616) (lf 8191029990041315360788) (lf 1597579)) (node (lf 12013887651) (lf 8043618169236979400728) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 102262098051116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324303) (lf 119855223881804) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 1138814) (lf 8191246166121964421146) (lf 647215)) (node (lf 16040583343) (lf 819740897712635932) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708356) (lf 837768491838160948) (lf 118761551708356) (lf 118761551708356)) (node (lf 13872496543863466164312) (lf 1008926171754922074) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136316053) (lf 1008911876090232843) (lf 7231979457584931782704) (lf 117110136316053)) (node (lf 8120606745) (lf 12214255660) (lf 8120606745) (lf 8120606745)) (node (lf 1008925627905638552) (lf 837769593363054646) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3309863) (lf 7231799291609604079624) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 136347495776267) (lf 8781695136252470034526) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 1032268) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1035930177333149754) (lf 1859747) (lf 1859747)) (node (lf 3490139) (lf 8560262102494514708488) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 810733703893778460) (lf 8191327227616722354196) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 83571340050456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 126450682921004) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 8265105231896812109908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574581133446) (lf 9329049644) (lf 7969849213937586257956) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8264952078723155656732) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 954862082686812212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 1117015860944126048) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 9329049676) (lf 7305793463174249873470) (lf 84023517438318590189256710)) (node (lf 104466155389082) (lf 12080218164) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489179290) (lf 100063074943030) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309881) (lf 7969732104954111623176) (lf 3309881) (lf 3309881))) (node (node (lf 6375596059) (lf 702645112269930520) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 123159932829786) (lf 6912925767) (lf 6912925767)) (node (lf 61029942616135) (lf 8265096213702441074752) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 7969660049559096819724) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 12080021515) (lf 7969786155846221561878) (lf 1630343)) (node (lf 95668988559498) (lf 981868288764755992) (lf 95668988559498) (lf 95668988559498)) (node (lf 15034097870) (lf 117656200593452) (lf 15034097870) (lf 15034097870)) (node (lf 2023651) (lf 1035944470044786772) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 1008905281637974068) (lf 7305793449980110340134) (lf 1712273)) (node (lf 12148162708) (lf 8264979100320919928860) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 8043744285419708792884) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 792710508083281932) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 1035945571099918422) (lf 8781541999571487998020) (lf 1677910037)) (node (lf 69823350956087) (lf 123157516910646) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 8265123229802647207990) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211591) (lf 7674611221371986198536) (lf 3211591) (lf 3211591))) (node (node (lf 15100797085) (lf 136349643374616) (lf 15100797085) (lf 15100797085)) (node (lf 5436399625) (lf 16643981418) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526567) (lf 9150566950839874437184) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 8560027917512914272268) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 8191246158425383026700) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 6863008534118911098904) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 954863182198259756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 116556688949324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 15033524320) (lf 7969930271034297679894) (lf 702640716170477700)) (node (lf 4228243495) (lf 105563585773596) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 136347898544172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 1035945569556414550) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 981886982677020730) (lf 8560145027595900534826) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 954848891365916700) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 1035926878798266420) (lf 8120901657) (lf 8120901657)) (node (lf 3391773) (lf 7453115184498247565320) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 123152416636939) (lf 8560226109981379395658) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 8486367067296275890234) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424597) (lf 7674737322161552801800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 981868290710913048) (lf 7010510426915794632724) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 8265006119719660945432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465227) (lf 954868679756480556) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 1117015860944044108) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302673) (lf 105557411594251) (lf 8781650062872800903194) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1008892084880769052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118761551593620) (lf 837768494254080052) (lf 118761551593620) (lf 118761551593620)) (node (lf 16712007896) (lf 1035947769519194202) (lf 16712007896) (lf 16712007896))) (node (node (lf 117110136283269) (lf 1116998269764829248) (lf 7674728336952530599984) (lf 117110136283269)) (node (lf 1405189058732671000) (lf 14227767340) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1794139) (lf 7896071254737473241142) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7969669054559328321544) (lf 3309867) (lf 3309867))) (node (node (lf 10478020865789331144716) (lf 136348502524016) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 15638225093) (lf 1116994970223247418) (lf 15638225093) (lf 15638225093)) (node (lf 3408225) (lf 8781695088973470040072) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 8191048005539336503318) (lf 13221601413)) (node (lf 1035923583015338118) (lf 954846691000483864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 8456339500) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792259289136) (lf 9150548947436481200212) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957261) (lf 9329164332) (lf 8191246171619522560036) (lf 5435957261)) (node (lf 12148170899) (lf 9150395794262824747036) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 98963160662068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 1117015861346893920) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 963886877550231636) (lf 8781532989073698357310) (lf 100615582834835)) (node (lf 4094124085) (lf 123157382692916) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 8043735279319965663286) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 7010510420318724866056) (lf 3522875) (lf 3522875))) (node (node (lf 1302683) (lf 98966247473176) (lf 1302683) (lf 1302683)) (node (lf 127008023109831) (lf 136354072559706) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365607) (lf 9150539929242110165056) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309935) (lf 6051207673089068548108) (lf 3309935) (lf 3309935)))) (node (node (node (lf 684626317392527492) (lf 12214951990) (lf 7453340372176197894166) (lf 684626317392527492)) (node (lf 33538393350187) (lf 8486511163792654336024) (lf 33538393350187) (lf 33538393350187)) (node (lf 123159329751184) (lf 119854284357676) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 1117009263874359380) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 98965375500340) (lf 7674737338654227218470) (lf 1812127763)) (node (lf 4228309043) (lf 9150422815860589019164) (lf 4228309043) (lf 4228309043)) (node (lf 48934106603545) (lf 963869283820683316) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 855780694075883568) (lf 3293455) (lf 3293455))) (node (node (lf 1677893641) (lf 1117010364661170262) (lf 8191291225207982391364) (lf 1677893641)) (node (lf 96114251527134608856825886) (lf 136351656640566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195735) (lf 9150566945342316298294) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342663) (lf 7674638242969750470664) (lf 3342663) (lf 3342663))) (node (node (lf 10537345169) (lf 83567984345112) (lf 10537345169) (lf 10537345169)) (node (lf 5973352517) (lf 16644030584) (lf 5973352517) (lf 5973352517)) (node (lf 131407143297191) (lf 1008911877164236864) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 7010528436916257636364) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 702645113813434392) (lf 8191327223218675843084) (lf 1335429)) (node (lf 6644097059) (lf 7896026202248525037592) (lf 6644097059) (lf 6644097059)) (node (lf 119860593516682) (lf 100063074762796) (lf 119860593516682) (lf 119860593516682)) (node (lf 13355992209000575352874) (lf 117655261069388) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 253969) (lf 1106032) (lf 8191327228716233981974) (lf 253969)) (node (lf 11879702695) (lf 119857237147676) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 7822239241346715402292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 117656200757334) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 1116994971229945914) (lf 7674737340853250474026) (lf 117108257235091)) (node (lf 4362526773) (lf 1008892085552283676) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 1116991671688364084) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522845) (lf 7010429355525432049672) (lf 3522845) (lf 3522845))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 8560289160376162697290) (lf 102814874558611)) (node (lf 1441187619047702576) (lf 136352327729216) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101272273) (lf 1116994970222952506) (lf 15101272273) (lf 15101272273)) (node (lf 3359063) (lf 8781541966586139164680) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 83569997447179) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 12148056197) (lf 954846689524023320) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 105560230330412) (lf 5302214727) (lf 5302214727)) (node (lf 16040902830) (lf 126452293746764) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 9328754732) (lf 7674611236765148987428) (lf 1433739)) (node (lf 12886352046) (lf 1116978477548273692) (lf 12886352046) (lf 12886352046)) (node (lf 48934106488855) (lf 7822284277342989189172) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 1117012562409291866) (lf 1007675) (lf 1007675))) (node (node (lf 7822230218758660702340) (lf 119856096297036) (lf 7969930285327948841008) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 15435874348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 9150449851752004452406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 7305604282303086018568) (lf 3211569) (lf 3211569))) (node (node (lf 1279055281468375052) (lf 85772107743256) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8338874188302428700867) (lf 14228111444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235326117) (lf 981890277923455040) (lf 15235326117) (lf 15235326117)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 85770967531548) (lf 6272640665065582018582) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8043744270026546003992) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 116555346772012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007735) (lf 981901274516242516) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 864790093561856052) (lf 7010528451209908797478) (lf 9731940489)) (node (lf 12550824099) (lf 7896026204447548293148) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 7896161325630509187124) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 126452293828710) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 7969903271426765963326) (lf 118209782145171)) (node (lf 4362575917) (lf 136351522422836) (lf 4362575917) (lf 4362575917)) (node (lf 69825498701911) (lf 954863184077553718) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 10201169944) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575865442438) (lf 15033303136) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108203214782563847118569510) (lf 8486466149786613104704) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3441009) (lf 7231799293808627335180) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 12886007872) (lf 7305793441184017317910) (lf 106507)) (node (lf 33538393350157) (lf 1008889887871205400) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 123152416636972) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1117009264277127252) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 7969930279830390702118) (lf 14161191059)) (node (lf 3691307031) (lf 8265006121918684200988) (lf 3691307031) (lf 3691307031)) (node (lf 8120901719) (lf 8486484157588052852788) (lf 8120901719) (lf 8120901719)) (node (lf 3162391) (lf 1071953476190060592) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 1008926172627337306) (lf 8781623064364780814404) (lf 10268893333)) (node (lf 106115691405487) (lf 117660227125306) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708973774) (lf 9150593966940080570422) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195211) (lf 7305766411889671651336) (lf 3195211) (lf 3195211))) (node (node (lf 15100780689) (lf 1008889885857513496) (lf 15100780689) (lf 15100780689)) (node (lf 5973254153) (lf 98961147199532) (lf 5973254153) (lf 5973254153)) (node (lf 8781695141208057757862) (lf 1035933475868033088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3187075) (lf 7969759128750899150860) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 8560081960708442816524) (lf 548869)) (node (lf 864778000343957648) (lf 7822230218754297856024) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 7047159817) (lf 98963160465452) (lf 7047159817) (lf 7047159817)) (node (lf 66528037642343) (lf 105561572900928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269899) (lf 14228185172) (lf 8781532967083465801750) (lf 1269899)) (node (lf 3288719403) (lf 1116976278525575192) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 126451354222636) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 981902374967394390) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 8560289140584953397286) (lf 14161240211)) (node (lf 100617327796375) (lf 864776898818342940) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 8486511179185817124916) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 999913474338046032) (lf 3326231) (lf 3326231))) (node (node (lf 10268876937) (lf 119856096477274) (lf 8781587036667273412678) (lf 10268876937)) (node (lf 105015911309471) (lf 12483166266) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 100064014712886) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440973) (lf 7305793433487435923464) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 819738704125280280) (lf 7305586274501646270484) (lf 1597575)) (node (lf 11476983971) (lf 9150404799263056248856) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1008908577555300396) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 119853881704524) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385031) (lf 16644137080) (lf 7969849208440028119066) (lf 385031)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 9150404814656219037748) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147497) (lf 1008926170412744794) (lf 8121147497) (lf 8121147497))) (node (node (lf 117108525703317) (lf 963875882433953856) (lf 8560262121186212380714) (lf 117108525703317)) (node (lf 8120623129) (lf 85770363551772) (lf 8120623129) (lf 8120623129)) (node (lf 136903762026649) (lf 7896044233139708969014) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211559) (lf 8781316786604770230280) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 126452897923174) (lf 8781650092559614853200) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 868428) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 9150548933142830039098) (lf 7181459491) (lf 7181459491)) (node (lf 3391835) (lf 8560226073697495678984) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 8191246162823429537812) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 83569997873176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 117653516156972) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 8456634444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 123154631229484) (lf 7674638258362913259556) (lf 1433759)) (node (lf 1466419) (lf 810733699934355484) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 864790092018352180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529086) (lf 9150621011627589025888) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836387863) (lf 9329000524) (lf 8781623053369664536624) (lf 47830836387863)) (node (lf 105015911211163) (lf 100067638165556) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 1008906378532192310) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178809) (lf 7305649318299359805448) (lf 3178809) (lf 3178809))) (node (node (lf 1302559) (lf 7822122132363240767512) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 14362214486) (lf 14295801989) (lf 14295801989)) (node (lf 127558517031076) (lf 105561572606016) (lf 127558517031076) (lf 127558517031076)) (node (lf 3359083) (lf 7305577262904345001996) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 360459) (lf 8781397859094644441110) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 9150548914451132366872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096337) (lf 1008923970718318636) (lf 7584096337) (lf 7584096337)) (node (lf 811091) (lf 9150593983432754987092) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 963869285364187188) (lf 7969849215037097885734) (lf 11879456905)) (node (lf 93091568025196665124454420) (lf 9150404801462079504412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 954862084565925940) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 136347898544240) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551422750854) (lf 981902375571374166) (lf 7969885260326791331908) (lf 7896026205551422750854)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 963870382929657910) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 6494019600652427411464) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (node (lf 4765294601) (lf 136354877866086) (lf 4765294601) (lf 4765294601)) (node (lf 135805324288199) (lf 8486484164185122619456) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391859) (lf 7010501415318493364236) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 8560172032700990390284) (lf 286739)) (node (lf 1008911880251703440) (lf 810731503327019032) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 58829979623499) (lf 837769590141796396) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016103) (lf 1035944469373550668) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217707533) (lf 14362435670) (lf 8560181045397803286550) (lf 42334217707533)) (node (lf 3154468903) (lf 98966515908636) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8456585260) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 9150593984532266614870) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 100064618856502) (lf 7969786166841337839658) (lf 29139004497941)) (node (lf 135801968320663) (lf 954848890023739420) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 1008905281033994292) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 6493884492663606050824) (lf 3277083) (lf 3277083))) (node (node (lf 972861642219094152) (lf 119856096591962) (lf 8560289158177139441734) (lf 972861642219094152)) (node (lf 864796144299262110) (lf 116561118134336) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556818520) (lf 7822284280641524072506) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342673) (lf 8191237149027105013768) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 8781325800401094754324) (lf 1335443)) (node (lf 15235113123) (lf 837753102030815256) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 1116994970222805036) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291535) (lf 1035951066443415628) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 98965375057964) (lf 8191291202118238208026) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 837755296490553372) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 8264979113515059462196) (lf 118761551708308) (lf 118761551708308)) (node (lf 16712122600) (lf 1035947768177016922) (lf 16712122600) (lf 16712122600))) (node (node (lf 99516339626117) (lf 1035933476472012864) (lf 7969849220534656024624) (lf 99516339626117)) (node (lf 8120705049) (lf 12482723884) (lf 8120705049) (lf 8120705049)) (node (lf 1117012018962530456) (lf 837769593765707830) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326247) (lf 7305586267904576503816) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 9060728938) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 117661971955796) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 102262098444346) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 8781623031379431981064) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 819740903148535836) (lf 8560262109091584475156) (lf 13221568645)) (node (lf 127005875298467) (lf 7896161310237346398232) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 7114162220) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662138960) (lf 8486466160781729382484) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 136348770959404) (lf 7305793448880598712356) (lf 1187857)) (node (lf 12282405043) (lf 8486313007608072929308) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 981883680853688372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 123153758896224) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 9060728908) (lf 7674728344649111994430) (lf 84023517546404981246148614)) (node (lf 102816283967642) (lf 116560312827956) (lf 102816283967642) (lf 102816283967642)) (node (lf 120410617757850) (lf 1116992771199696950) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359035) (lf 8191093033839028895752) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 9150287705672744402968) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 126458467762266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 8486457142587358347328) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506539) (lf 8191020978444014092300) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1677860873) (lf 12080734260) (lf 8191147084731138834454) (lf 1677860873)) (node (lf 102266259726474) (lf 981868289167409176) (lf 102266259726474) (lf 102266259726474)) (node (lf 123159329751184) (lf 1008926169741606956) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023635) (lf 9150621005030519259220) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1008905281906409524) (lf 7674728331454972461094) (lf 14027202705)) (node (lf 99517749035156) (lf 8486340029205837201436) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 8265105214304626065460) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 936825696159399948) (lf 3211535) (lf 3211535))) (node (node (lf 1677910025) (lf 117654858416139) (lf 7674755369545411149892) (lf 1677910025)) (node (lf 69823350956063) (lf 126456051843126) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 8486484158687564480566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 8560054936911655288840) (lf 3227975) (lf 3227975))) (node (node (lf 12953313433) (lf 10201579544) (lf 12953313433) (lf 12953313433)) (node (lf 7047159879) (lf 1032298) (lf 7047159879) (lf 7047159879)) (node (lf 127008828350631) (lf 981890280339488832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375481) (lf 7010510422517748121612) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 7969930265536739541004) (lf 1106053)) (node (lf 2885984291) (lf 7084369463003828371480) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 981884780365135916) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 981902372551442508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 79174300680324) (lf 15436144742) (lf 8191291199919214952470) (lf 79174300680324)) (node (lf 7449468967) (lf 10469605404) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 6863008549512073887796) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1035945570495938646) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 1008908580441292858) (lf 7305793452179133595690) (lf 83417800140907063963435012)) (node (lf 1107986125593821334) (lf 8043744272225569259548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 98963563561012) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 7674476113383164837896) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 123154631311456) (lf 8191327257303536304202) (lf 85232590831888008332066826)) (node (lf 4362592317) (lf 126456722931776) (lf 4362592317) (lf 4362592317)) (node (lf 123710025179345) (lf 864793390150582330) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473749) (lf 7969885227341442498568) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 981868290979348504) (lf 6494019607249497178132) (lf 1089541)) (node (lf 1315075282931302404) (lf 864774698452910104) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436465223) (lf 981890277923356716) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 123153758814284) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433745) (lf 105562444922924) (lf 7674593222366639472676) (lf 1433745)) (node (lf 11216124826914795126800) (lf 1035913683047645212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 9150422829054728552500) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 119854284488794) (lf 1040507) (lf 1040507))) (node (node (lf 6641530511650192507012) (lf 1116998270033264704) (lf 7674737344151785357360) (lf 6641530511650192507012)) (node (lf 1405189058732654616) (lf 14362001452) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 52232909840411) (lf 8265006136212335362102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 8191029983444245594120) (lf 3457325) (lf 3457325))) (node (node (lf 1279055281468424212) (lf 136348770959472) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15235342531) (lf 14227947604) (lf 15235342531) (lf 15235342531)) (node (lf 15638225061) (lf 1116994970625966138) (lf 15638225061) (lf 15638225061)) (node (lf 3440993) (lf 5534689831825006821388) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 963856091224653852) (lf 6272631657866327261206) (lf 11074183301)) (node (lf 1035927981061849222) (lf 954846691403137048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 981901273039798316) (lf 14966972615) (lf 14966972615)) (node (lf 974965) (lf 8265123246295321624660) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 7969930278730879074340) (lf 3288473609)) (node (lf 12550856883) (lf 810733703289798684) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 98963563315252) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 1117019159479009382) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 963886877818667092) (lf 7674737351848366751806) (lf 118207768879251)) (node (lf 4094124077) (lf 126455917625396) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701915) (lf 8265096208204882935862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 7231871349203642138632) (lf 3244351) (lf 3244351))) (node (node (lf 1302679) (lf 100065759117336) (lf 1302679) (lf 1302679)) (node (lf 963883583311200390) (lf 14630764634) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 954868682575216704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342703) (lf 6272568601973985820684) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79174032212100) (lf 12483354682) (lf 7969849206241004863510) (lf 79174032212100)) (node (lf 26941055131661) (lf 1008889886529028120) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034097808) (lf 1117012562409111596) (lf 15034097808) (lf 15034097808)) (node (lf 1728691) (lf 116556689129556) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 98963563118603) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 3691405351) (lf 837755301054070812) (lf 3691405351) (lf 3691405351)) (node (lf 6510288983) (lf 9150548929844295155764) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 936845487368699952) (lf 3326223) (lf 3326223))) (node (node (lf 5972893717) (lf 117656804900950) (lf 8560226106682844512324) (lf 5972893717)) (node (lf 96114251527134608588390430) (lf 12214845494) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195727) (lf 981884782781349942) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 7969786148149640167432) (lf 3408201) (lf 3408201))) (node (node (lf 12953297049) (lf 954846689523761176) (lf 12953297049) (lf 12953297049)) (node (lf 7047094341) (lf 819754091852234796) (lf 7047094341) (lf 7047094341)) (node (lf 135805189808295) (lf 9150593972437638709312) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473785) (lf 7231889365801174908940) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 8560262104693537964044) (lf 1597573)) (node (lf 11208532131) (lf 8264961083723387158552) (lf 11208532131) (lf 11208532131)) (node (lf 119860392116362) (lf 1116992771199516716) (lf 119860392116362) (lf 119860392116362)) (node (lf 13355992207350703931434) (lf 1117010363385823308) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 385041) (lf 917515) (lf 8560262110191096102934) (lf 385041)) (node (lf 12819243183) (lf 123155772080156) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 7896026217641687826484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 1117010363386036310) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 1116994971498381370) (lf 7969930282029413957674) (lf 99516339626131)) (node (lf 3691421721) (lf 1008892085954936860) (lf 3691421721) (lf 3691421721)) (node (lf 123709622509721) (lf 98964503134260) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195173) (lf 7231790284410349322248) (lf 3195173) (lf 3195173))) (node (node (lf 120407060603027) (lf 1117015862219309152) (lf 8191327260602071187536) (lf 120407060603027)) (node (lf 12953575601) (lf 12885934144) (lf 12953575601) (lf 12953575601)) (node (lf 123709958062288) (lf 8265096210403906191418) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408215) (lf 7674755336560062316552) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 83571944325144) (lf 7453367392674450538516) (lf 4630585349)) (node (lf 98967120789636) (lf 963853888912982040) (lf 98967120789636) (lf 98967120789636)) (node (lf 6375989323) (lf 105560632983596) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 7517061196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 119855827861548) (lf 7969759141945038684196) (lf 1695883)) (node (lf 11879694480) (lf 85770363043868) (lf 11879694480) (lf 11879694480)) (node (lf 47834326425623) (lf 8043645206227906461748) (lf 47834326425623) (lf 47834326425623)) (node (lf 208915397509180) (lf 119855224062042) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 7822230220957683957892) (lf 123154362794060) (lf 8191291214212866113584) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 868396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 864791192469504054) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244337) (lf 8191047997842755108872) (lf 3244337) (lf 3244337))) (node (node (lf 10537361557) (lf 702645107706527768) (lf 10537361557) (lf 10537361557)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 1908933) (lf 1008911876090331200) (lf 1908933) (lf 1908933)) (node (lf 3539297) (lf 6272559594774731063308) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73735) (lf 85769020735499) (lf 7010510428015306260502) (lf 73735)) (node (lf 58827831877675) (lf 8265105198911463276568) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 116555749425196) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 9150566961834990714964) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 864790093830291508) (lf 7969786164642314584102) (lf 1187981)) (node (lf 12550824083) (lf 8264961085922410414108) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 8043735278220454035508) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 1117019159881777254) (lf 3211529) (lf 3211529))) (node (node (lf 6715326495144419672198) (lf 116555346771979) (lf 7969930293024530235454) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 12080627764) (lf 4362575901) (lf 4362575901)) (node (lf 53332690001951) (lf 9150539923744552026166) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375425) (lf 7969741112153366380552) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 136354475212896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 963875880890449984) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457393) (lf 7453160222693544607756) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 12885426187) (lf 7453367393773962166294) (lf 221195)) (node (lf 11068316686594672508964) (lf 1035911485635477528) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107619411) (lf 123152819290156) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 8486484176279750525014) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 98965107228724) (lf 8191291208715307974694) (lf 10403111059)) (node (lf 7986405415) (lf 8486367050803601473564) (lf 7986405415) (lf 7986405415)) (node (lf 5973401625) (lf 981883681927544884) (lf 5973401625) (lf 5973401625)) (node (lf 3211543) (lf 972881980969123902) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507029) (lf 119855827992666) (lf 8781695121958818873412) (lf 119307280507029)) (node (lf 106115691405471) (lf 119859250413626) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265145767599913156766) (lf 1008906380545622070) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260747) (lf 7674701293364533772296) (lf 3260747) (lf 3260747))) (node (node (lf 15101075613) (lf 1035911484024389656) (lf 15101075613) (lf 15101075613)) (node (lf 7046995977) (lf 954862082686615596) (lf 7046995977) (lf 7046995977)) (node (lf 9076843046387410583718) (lf 105560633327680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3219847) (lf 8560054939110678544396) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22414d80cc883b022c20e531585f209322b9c6c30ae54abe05792af02994c4e18483928843022c210531197ca2fac3158bf2a61f01ac14e80cca61b03ac066530b86024a6a984c30125a14c1e30991d2a52b4a54057530581be033237bc6f7015d4c0e3618378a603185420a46ed8dda02ba947d28f048d4bfe0b7929aa5f74bec05747e7900a1f9c3354b6186d62d8297ec05f25f91b86370873ea5fb00f40384377838e02d406386c306ee0e54161529b80be4aec3d8872d048a003c002929aa577017c372870525754ab6956824aa5f71bcc3acc7d30eb11cd63d88734a5f301a40f284d302c11dd63ae8774a53f1ec438846ef8dde02ba36fc33b015e4a7c0ca41178dbe045a97bc057043e08fa131c33b04c54bd623f85550a7949fe035927ea5e7020413152f190261d464028750a5df183c35746eb8e6a1ec437552ed8d064bae2ab9224a57b021407092bca5d30a7412952e78d7e1fc440288028db31b643cc527f853a49fa972c4770b1d4b8e40987a7900a1e9a970d2b10e651fce3fa87f28deb1bd405752df8f461ef440c4793900a1e4a3a7c12505d91b6e36d874e8d931a342ae86c8a5070b341b8833e901f037c941480190021afa37dc811101e49aa36fc6fb0ffe1b7a96ec44f01994b6e22d8582a5b3013403c52d78b2e139a96ac2190bae0932969c7ed0e511b863f686e0a5a3018405792af02a54b3e408874ea59b03b42ce820ea59703241c951d38cd61afc8e987e4a5934b1436452c78cf649ac962c6bf23a6203a403c8070d7d4af6029809484cb02040318219257a099439387318ffe1cc2956d2ad0e514b0e03192bca583189c64346f18de202ba3b7c7ed0edd4afe39687b10ee54af610c8246a4130ea426083ce8e0305bc942404b80964822368c04d01d11b3603080d702de02bc37686f10d9a1b4436e8701257701c4001814aa57301348f252b781260ad4373c6e70ffe1cf295ac04b00f14ace045844901991d063a080aea5631fb438052af8e024ab63f686f08e831bcc902814a8dab1b543a05283810a070c94152ab8dfa1d1a954c62714251bf63fe86fca50b01c405792850db91c3e3e9870ea54f07640665297a4220ad2392d2970e494a960e4814aa5471ff4392407380ce01ca385c7ff0e151dae3fe876aa54302bc94fc70b0ffe1bba94ad2950de906ae04381aaa53b03dc0af47038e061f4c395529b829601c494cc6fd252f1ff436e528d81124a3294ac24525271b54396529190261f2640287c8a51f1cb405786d50de94a36152826e835f021c0d7528b843209120d7c0ff035d4a2615a9287815e1cec942c7fd0dd94a0e0288094a50301ac154927f843e094a3efc06b0552087c12a46d78ca2037636b87de80eb037403a527d8d061b1c8e2d1c50d5949ee00f8033047d49e602780e8a4ef021c0d7438d88ae161a1c5c38d018e0e2a912c50f08ce183491252758a321ac2939c229045619e236cc6d90ff149c60ad8316a4df1a1430586aca4db064c0db526b8d06492a91ed23d0e9d49a60929264a4cf1a441e684c2a4cb0b3c17652518d7e16449288802a4c71a6c3585261a4a6163a3afc22300691b6e36d875ea4bf1a6492ec5210d61496e34786c8a4b3049492bc2d105d949562c692538f26494640287b4a49f120c28d924d824e12ba925c6b70d9149261689247825a0bb2922c629079a461a3f4c7e90cd51c5e38b87958fea1e52921c44d01da0332920c6970d5d48fe3c887a590221e9291ec8110fdd48ee07582baa47319ac3d487f50fd148de26192358f221e76408879ca4670d2c1a682dd04d91d0e3fa8742a4631a5427d922f82921312916c2a504d548ae151826ca4531adc362864f244f203c40887d8a44b1ab4911c58d08ef1fcc3fa87b688db11b405c8476a44319f4278847b0935487e00d8031079148761a5834f2437022411082a504d9486626f84db021101e60338078a42f022c22883b3084148560be80f7026d484e9098fa307d63e5a909d20d1f4e0fbc7ca52118e4a1ff439d520f81720324104520d88020fa47cd520b80da0f6434e83d6a413019c072818700e9481e3b892058fa61c0a901c3d90bbf177c2f38678a4030b4417551ff83b6160a112c0bf018a00d2111c223044a19e28fec06d08a20f5a8fdc6990af947e622d80cca3ef03f424a504d8cda19cc272502da09a40b425e9046a3eb076c2bf51f38d2e1aca235c43508d547c60728067031a01d28f7c1890a6547b607b8138842302cc060820c8417084405a820aa3d7166c8f4c44d08e9479e063820ca3cb019c03b44e98542190a271c4e90cde138a20cc08b075a10622c0c06d07560f622bec581019215f2074c06701d201da8f1c1db0b3611342c151e180ce03a403a4419889210628efc44b07ad4776246848f0cee0bac8edc23d047600d28ecc6bb081e475e29d91d58d7e1e948e9c81110014746153826ea39f089c13551cd8d76103c30e427f8d7609fc39bc6bf0e6e1f8440451cb8cee19bc0ee81df0629472635d840f0a81471e2fa91b8a38b1fbc8e1c811101d470608381a89ca7394c73284f31d19394e27c85051ca546fe2438489006946f61588654a3771af4166836906a60cf28dcc2270546096a8dbc6bb0aaa11fc29d51b596da13e45b451b3972213e45ca51b1864a2dca356c67b0d5946be23184671c69) (ReplayFast.packedGroup 6 0x1e243d553bb85a20d229dcc2cb06814ede110826ca76b020c03e84650859439603f807d06be06e283ac7b50b1d418683a906105fa43929d9c47d0a811c663c487188ee7018c3b9876f25261bc40058246a60b021498250a9803608fa82ac33b06f1414e82981c92765414e82a905303a242a282ac1cf0396074c82a537d81da4df29d9c1cd039641e29d8c0d901a2035c801524383b6490a903c06109821ff49038152a0eb418483a53af8af24eb62458548a757077407f81a6a753041416881a6a74f039c9d2c04f23c94e8e2d58034a743122c2ba8548a73f03e40ea81bf034d4e7615f939b819611c294ac07f00c60a540e592948bd717ac2f88678a7334a8c98e43b7876e0ed433c46df81020a4436f539787620f229cac44b07b14e4e24184aca7230e7c9c7c1d9071d4b869708266a71b11641ec538b859e0baa9c4c0ef05854e1e0f2815ea70b0bf498e5351851e086404080630de21bd4969873526a14e0e15082bea7030be498e532f80d24cba9bfc0d1007201c29bec59b041908de38f8236a6f70cec0e58194a6f30e4416b834ea6ef0dfc0665329853e079c99451f983ce47e29bac139028203ec175537381ee059a9a1c1e300d24d0a9b8c5c907b14dbe0b0803107ad4db600d8072a6bb4d7419e536b87560f5a186c30d060a19e29b4c2890b9e192431951f9855a47e29b3c2fd254a1c0c1255349a6924c729b2c74b0e554d8e17e92a4a6c3137c1eb535f8f5a14ea9aed2cf10014d6e1d584cf07ad4d661d583c8a6af13040a95355855a190a9a9c3ab07bd4d46122826705e60ce41c4534f896e17241ef525ba4b61cca9a6c0f702bd4d2e3b286bea6931cac3a58330a68f0ab4995c45901994c061568390a5ab05d403843b187620ebc33c52c980a6025a963c07125324a9295bd2c50d894ab640192978f761632237c0ed08dd4a3e3c58802a51311f4941c3c1093549f60268072a4b74b4c98e431982c21a841894311862219c418c521387da43fa2b2c1d30ac948360319296a41301f495b520380fa4a22408c063251d203603192ac90171adc964480980da480a394c0630e51098e0408262900b020c9804573888e15ca3ffc06525a91ff621f92088feb1adc96347ed8c0a484a3f5c06d2655099614782648fd31af494147e18d6e49f23ebc6b724b51f56201920c80e3017c03846218d72188230ec6b90c39187e35c861e8c371ae430d46198d7218622a1c6bb0a8514fe35d853e8a771aec29d419580fe0652122c0630489065e03f8196833301fc0cc409380fa024a1e7c065079d09260318248849b018c126424780c6091a125c0630495054e0308152829b01840a6414f80c2053a0a8c06102a1052e030814a8827020c20947d388ca10aa173c67f05cd127e33e849e894719f425144a18cfa128224ec67d0939099e0408266882b020c20a46c58d6e1b1219ec6bd0679150635d85408a7b1aec29e43418d7a0d0219fc6bd067d126e33e849a8d8f1adc36346cb8d6e1b2a3e1c7f50fd11ef63fa87c28f431fd43d04785900a1faa3b3c8050f091c5640287148d9f1fb436747498fda1d22376c7fd0dd91d963b387648eab1d9c3aa47458ece1d1239cc7670e711c763b3871c8f771ef43dd47ad8f7a1eb23d1c7bd0f451e663de87988f171ef43c5477b8f7a1dea38dc7bd0e351f363f087cc8f8b1f843e247898fc21e223bcc7e10ef11b4e40886d28f8f20443e347c190221f023aec75d0fad1e3e3ae878e8ed31d743b447b18f621f523a6c7b10e991ebe3e987ae8e971f4c3a5471f8ffe1c7a35fc80d0d7d200e40586be8fd7200c35f47e590121afa335c7eb0cd51b4e3f2866a802b1b4c00a46cf8d9e00529a2c33b03960a441b9531d80c64c72952c0f500c24a92974c06b25d14bd635d92f48d931adc36452758d3249d2915c089245548b6044922ca3bf01b48ef51eb81da47aa04dc0850135025e0428096a38f01ac8e3425380d6094a20dc08b0835107e045841e84b701ac12d425780d6095a12ac06b04a90966035825884d70224135426d811209b2137c08904dd473e04491ce84e3022413843d980da0f620afc06902bd0596034816482cf01a40b3407b80ce01ea04ac08501290266042809882c701a40b1416180d205828e0c087238106a604381a8834f021c0d341ad810e06b21edc06d07b50f7603683dc87af01b41eb51fd876647f28f8c04f23e146e603591b8a6870ab496e529d83ae01a40be929ca5f701a40eb818102bd01d6024806700e915a6011803107b115962b292d102a615a4382875b06f115962b3856525f60de29a0c59d08e94cfe0ed859904114cf62cc820a87bf01b41ef533b8b06161499cc48b0a9d4bfe07684708eb71ec43ad529f81ae4bfa396d29f0e594cde14480d7266b05bc0e4928b85fa4a6a394c29503960cec94583790e521fb43ab506185f20bec83053338aba31923c0c75d0f014a5e945825f252d4cc66008c77065630da997c1d70199474604491d08a7314e48e9532d88ae180a944c27b01a64a2298ac06326291bce3049228815f1bcc057532b81de112c066532981de11340664077804a007403b53278b32139a992c08125a14c8e2ae8e7ea64303ac987476d8e161db2980c3a926014c7e75d8ea70aba3a02956d2ad015d4c76147928aa63703bc98b53198eda1df63ff877ca62f)) (q (ReplayFast.packedGroup 6 0x1a441f89098166031423a483fa12e05bc7d248398c52469a2c9c59309da24242908839108a1a2c2c687b323861b14314883e9213164c06080c50b0a172406280c3016601b403584750c8643fc8c185d7234d164ea8185930a42149c276885524822574484890a92bb490442a80c1018a14842c284ed018601ac034951112ba0e44a5689910d260f348834991925e0db44d3495d8182031429085852a22149c27686af0ce21a0434b9107079a26444ae858d0f6a1e4c0fb8189282e216c176811511e1441e06080c50b0a01ac4bb896912da16343d991c30d8a175c2e69106aa2301b40358069211a0bf487c550faa1a492a2c9c4ed018a030441c884510aa209c35786710d3220c42c2859306ce543a2c9c839018202cc0358069295a0dc4414834b032208242c981a10f6a20d43d392f4aa1f1f5ca86d2971031215634d86ae903b215440e550b90e2207c18f886aaa0f01ac03482cf062d242648489072a0e2412a84c5a90bfd541e23d92670b1a54163ce87b2aa07183c44b550185122042945c16f251553fe3398677046153f616b834aa9f70a5c1234079809e01e2989c22507b148ae2f493188e23089c91546eb85524c4a374d27304a5098e19d827704c60654001800f0dd5098e388870f0e6a1ba41318005012553e61cc82b8a9ef14dc0cc530383a60a6498146eb850e1baaa7ac1c901ea054aa79c06103a21bd2a78c48d077619e2a77c0fb003a0b4c09b417d82fa0582a76c545242d2396147824c8567073c0a942658106185410c8811048e099439782b30eba18ca417c32916b91eae3e687aa903b2074417811510452156472884d02262152472c111021e2392a75c06902c200a406654e980d6095401580cca9cf1a1435654e58906538e3508678a9c3122c2a493fd09d5537e0ec943ea9bb155ca6d86670cc2186494886c4a9b7155c16294d0a9b31a0c35654d786ca0244a6ac7e50f1210c2a69c6a109c153462ab853a8fa74a3c3e954cf8c4a168c30c54cd82f21652a65c52527e1532602a809aa98f0e841578650a98b149c35854c38f0a5306332849ca97f1e742625067a0f60be483354bd85fa43aaa47c111291d52ee34985a323a552e633e94b7859a0dc49ae54b588c6193aa59c0bd017602c41c994b1857e0e82a57d4af1fc2108c7ee54af884a109c84054ada0f20bf487454aba95625f42b389a2a95715542ae898ea95300ac12954a788ca4ab2a52c5530a99528ea20858ea94314b4358549f8a3a4fd2a4ec2030271526e8e186c6a933042c250466b8cd61e6424d5497881e46daa4ac0bb01620822861c51727b5400613c827320013f9e7f382772185524e207853aa92311f424e548d8116021ca46548f88f613d424e548d890a153aa45c8190f761642a44c7e501ba193aa43c6d70fc952162d48678a9074b14363535d8d7a0d5c9ae54818fca0374329547f817602c410646e58e9a1b9208bc0d1022e01c2a3ec5570a7951ee045808726711b6636c849ca8f31f0c40a53c9a792201aa3bd3f7093551d6151822704a951ce0759471853a0afaa37c29d263151b602a8096a8d7056c24184ad09ca139c22b8580a8d31adc31587851026516a9aec25f26b908be116822f0cf141d68db84f90aaa1e9c83a546781020a1c37a5319843e0952239c585016a11ca20ac43d07520f3c98c8414a8cb16642c2546388820ea42eb83cea8c303d4957545f810610fc376458b852a074c37845718b1615c2a2ec1df068e069aa2dc68b0d8d516607592a6a8af03ac0ed80cca8ab11641ee5453889611c2a28c29b044209aaa27c031287246fc09c46fb8df61fbaa26c48b2799512e21284231f895126328944781ba1fda0b8cfcd02e23eda971d2e30a79511607680df1f951bae13b86eaa107100c1fc9082a5e7015c09e46eb81261bac97954438bea096aa20c7bb100550fe04482a5019950f607980f51f713cee08292769e633cec30a8f30a55f0184957543b84ee086497954398b5e50de34f8678a86b02e405b86408dcf1b9c15b4077819602e403b8254a867192c15c543183ba03fc0b3542f899e50b622b83dca7fb11449fe542b83be0d1c1528388a8530d9404884310e3206eaa13c61b284b0d9c12e8348858b1eb440c87ab0f9a189c30c865f0d890af616280b70579508e1bd82d7069150868e186c4997332e41b08c30a83f18a4a0ec4672451506e29486b4a8331194914506385f6418aa0bc47b09de1272a06c47b2819498623d84ef0aba498424e541589de504e2ae86c92823163ca07c7bb1031503627786c9093a1e5440a540b8ce20bb2a04c48b0a95050607c81a68277050400d813aa80f189c36354058e2a1ed2a01c2a5072150061d086af06ce1a0436353ff890a12b29fec3b307b14fee33e87e4a7f31f9406e8654a7ef1e6440153f58d321ac29f9c5570b1d4fc624284aea7df0b441a745438ace150a9f6c79309354fae24284b2a78301f404093c0a7d320043e3861ca7cf056c9f2c6a109d54f8e16793d6a7c31a8418a53df890612c29eec7e50f9a187a9edc483095d4f6616782eea7af1a840ad8314a7ab189c30e47538f2a1d4a9e9c7930aba4f463da858ca79f1a840ad851b09c94f360d0854aa797155c29f53c98f2a12729e3c2a5071d4e8e2d693a2a78b1f1c40053c3890a15229e0c2b105014efe97386aca77b) (ReplayFast.packedGroup 6 0x162e031858a88e711342394571887215c2936c51b28d5481e0e89206a0ab0a4482a51cf85124a7a3f6c45f0fd9462e1ac926ca23b00ec96a511987e65492872d53523153eae31394dc93630734a7b482f865e20ba4d6c0ef28a5265614f94589303076ca32496f81de0afa2a1c47f0a85201621e88048ae7074c2b947ff85261ffa3fec0650ff90e9e21a83a692bf0634aac463d83c218f24a2d0c32a9905f60eb817c8dd7078c37549318556510a48cc36d0fad23860ed937c91a71784aab48c98a323eaa460c2a3239d22ee88e911907ce3db238cc719113e025a45ac41d083600cc1dc93cd04e122c60c1920e913f007400f885f84da032c20d483d8cce15023e7c1a10a9619dc1a7478d8f1a025c04d80b9129610723c6c01f00a24fac20f4719816e02e41368033083506e60dc889e8b23115c9ad41b991c222ec3e787190aa61e340dc87890f7220f4ac481ff132a11942c8483d83721e243e7867f2b1906e63e7807f0f1a22ec33f807d276a26544d881ff0d6e562442f86bf0e3a06e23c6c78d0f9e22d433f88c927821ce4ac586be8f1b1f3c498471991c21e3438c883d0f9e22ec041807d11624ed4216899508be26b42cf48b18f1222c238cc7cf2b1222ec42f8931118226549da871921c9230645d807f010601f44d6859f08be10b438c81b8907b1f3c45d867f11820684a26894b0a96153433b849106960d9c498896f12be106c1ad844913621a34405855d132a20f42cf48b586b60d8445a48c18f9e23044ca88bb0cfe01fc041807d130224c435d835b0fca200c3c487ad085a4ecc22f895f128a167a460c7cf11764ed43c4867f130224c435d835b0fc91e3647087cf11761e344ca93b50f061e248e187a52b1e22c446081a1289a152c33b834b06ce25bc36489b0918319fc46083612b19230603f808311a64f2c46048b192320d541b088b0923319fc3f286bd1231563e3e7867f2b1256363f2958b8d6e26c2ac4c36310bd1e3647087cf117601fc041807d135a167c22f81ff085a1e3438e885f06c606e24d6c7cf117625144af883d89da020c03e8463078210b43c3879509464884089896f0a3e20f24a2c7cf0a4614944d6832d10791f3e45d8945010601f404088d327aa1f3c3c5895188c610b24a5c1a12ad1251635c867f010602041b093e9010601f404087370502192c480c7e50f1210b245dc67f010602044a2894b11761ae41b093c527aa254247bc737050123ce16b831291c32384041807d11ee118c21687830f8e240447955878d1a1b12480c90111ed56163c587e2ab0712b433786b29203020c04093d51201560614e8258aaff087c12b557385fa55caabec311121955ee33a85feaaf30bf40b780f3007655e40a580a9013a1c96125872500e155e601d8705240a4a4c371824b013e4b52abbc677062d55d6168834a81c7038c04c5573842a0912472c21911c955c63c9849caadf0d8c1b28c0aaa67271c28489ce9e371a44343868d1dbd05de0bb8f1a8fdb0fb48b547d58d3e16a42fc421d843a1fb226dc21d1f4e1f547d6421daa6608721c6c4db071955b63818150aad7085414a8244aad312142a5556783c20502ab2c6790762558e2d88034a38b1a0c8e286c4aac30eac8ef44139452284c1908a8a874f0e9c2118412aabf0d3c1c9555d8bc64e32aadc29505f22032aacc0e500f518f622985450b0518ee31d80cb0c79555e336867324e640ae14e82548e3f085412282390e3e1c9a792cf2502de40aa4b4c04f00e525664b4895909f225524b4c50509e625a2aaac35b0592474aa7dc5d729f5550e034954307ce0fb4840555387c23e92aa8c47d09354fb63f8847d27d9540610a9500a88351042ca457f8b2e14d42bf542b85e650aaaa7c8e7079a23c2aa6c06900da138c06280c127e2160aaa5c1d109820532aa3d5470a6145ae8b583f907fe46128b5d165080a45aaaa4c6a10635551e24184b2aa8b01b4035869d0bfd550e03480671e5a55061f08f32aa4b0faca92553fa88e193aa9ec69d09d554ee03680690ce619b4275477b8ef61022a9cc6770ce213aaa9bc0d705121bb495786dd000601c21f7c3ef07f63e1a8c5d18b22ce101c8b5518b87fa0ffc8c5553587ce0fcc1f8917aaa670fc41f683f3234154c610c8810a5870a3c961552f818a02cc238546b8d4251aa39ec71f0e7954b67cd83e31f2154ae7cf84271e2d54a60d094fcaa4f009c00b83c88da70fb484b421d843a100c202918a843b460420391848437087410d86d2aa4b0f947c555238ce619b4273477b8ef61fe2a90c0c301660afa300c295261517f6300866d0bf9547e01c9284aa3b1a0c362546183925182a8dd2530945540e23d9266a07b05b47974f1f80da3c7c1f683f920793c7e03680671e420f8478f45938b26540c449551980da019c7d8918f080a3e627d8c3ed07d63ec2a8bc06d00d2019c7cc816f2119545634c86aeaa27044c251550388ce227299dc47b0935441e34d95069f571a64485c06d00d2120c273483f80da01a40338fab1e6e12f47cc45938b261ac42c9883f00d201b427186970d3622344388897079a544241fc0c501824fd42c245938b26242c41f495d849a1c0c0a9490b818a03040b480b3041224244ae890b037e4cec4c8c0c5004e106a4aec06900ce05d40b68f32921701a40338f2302de40a241fc0670b26))) (q (q (ReplayFast.packedGroup 6 0xd9c1a656bd863e353ab5dc6830d0a38f2b5cc69d0cf15ade38a81b68377200c048871b0f1610bc0dd83bf021612ca763ced510be3b1ab5ac48500b6015c25956b38aae1ea440a93cb2bdb57b493552918c56217c948945aad630b5c34d8678ad5f337c6758ce119c6155cb5456ada4465362b55c2d706a15aa642f92912d4d2b1623e847b1d091c6638c8aab06ba2b12b4bc35b06c60d8455851d58d6e19f46398c7d187a572c1ad91d4abcf1adc33e8c4f1c62389c1b095e6ab5f3544ad78e3cad131adc33e960f191a0d84af9462188fa1ae433e85a30c561a2c42f86210f96204c3e196970d8d341e3d287c71a0d284e665832f142518862d1847d0d7219f43d387c90fce4eccb448620ad4f18ac34586c4ad4b18ac1e0846122f15a8e23e9476ad4357d43c3842aad3f0c8460c569d8642305ab4dc6b92c1d5a661908c20ac1f19f4ae5960f23a95a5e1b382c706915a561958df8ad27032c019826cad130974b445691984231b40a48a04ad1f06441a6568d8d3219e2b45c11114255a260c882c7069d4de60d493789a0f217c67e95cb1a0d4de69bc834cacab1e54b2a84a2ad0f0b5ca11837b0d361c4418945478d3e022cb2894230a8e227c117963900695a162ae86c4ad071a6c189568186562b9ab3fc5a30c561762b3ec3211aad57263dd87a30f321a3423d855d2b9159ee16b96798d3e0c5ab3bc5212ceb1a6435956738916534ab38c0eb057659be0638206a8ef19f4a3b566da8460decb35c71111e559a6687862b1a0d596635c965918b5599e1908d60accb014c04d4d4186423502b31c3211829598633886aeacbf0c846c3565d8642306ab2dc47b093959663f287cd10bd56661908c12a89b0cac62148b58322152a42fc5a30c56186238cc36506be2fea20bc85f113e1c64388808b116a0684a2680cb0192105c112854b038a48cc116866f027a05f40fb9598acaf0d6c1b08c34acab13b435a565385920b9ab28c2d706f60d2a42fc02f0062217ab27c09110061e2c217564d86562e3ab25c31d1af959261958bdeac8f200c3cc95b2ac8b4f94a69815b0a65590e1958b98ac83124c0d2854aac7f0dec1d0563d86ce0e829fbd3f7094558ee2309440ac730b5ca1c56378aba528ab1ac3b308a2106a9bcc1a926f158ce6f791b71bc558c616b8387069158be34e8602ac5b022c8df84ad095e0eb4b15c121006958a61908b70ac4f159c29d562594260c9c654562381920e4223bc58f08ee1ab2a7bc6270ace4712568d4f715a1588607c8136ab5b143c27e8e8aa86750ccad6961f926a0c84481561d8cf619fc47d55b98d32497c90b926309c2138c246848f084203240af4e01ab723802b0dc7a727a15866018801f0279585e1958b9eac2b0cac1968a30ac270cb41958a3aac230cac6f753dd9c120ca45454027804e4f72afecd1d2bde3432ac9c68f06da1b1aa9ad5fd198107a60f480cca7bb0314210535baa6a4d6a41ec69909c11eae35c85a30d16564a32dc83d0cb2196c30f87ab0a8120f640093dd0f4a20f2aefccdf2bbe3392b07c47d0a0a572cafa87a8ac1b2b3c1af8cc2ac170c846ae56098656380ab03c60729cd581630686acac0718a430387e0ac03077407f81a8a473168c91c55ff8656373aafec325194157ee3dd8594abf3574424e55f788aa1902afac79505c61272af9cee51d7257c635b95e6abbf577c67555ef9a063eac69055ed86ce06441a54dff8c1e16a46ff55eb88ce5102af4c49d1d3a13b49fa55e7a3aa572aaf2c7c90fb6193aaf1c60f2481578634586290d89577e6738fab19c15776aee8e729bff1a5c2fc4dfb9bfe18a46fd4b0386c60d6c58154f1a7ea1484a7855dd8c5239aaaedcb9b063a2dcaaecc31d16ed2c1e1b1835b160d575e14a928aabab189c3158ec4aba7189c3158e6caba3045408989d0a9e30ee4018869909d653c416b815eab9f189c3158d12ab9b155c23391a6ab9711f4a6855c98936130c1f0858cab8f140c2788ceeab8b00d416f84db891e19e210ec21d09b548fe23e923f2765570ea68923fa47e126aae0c5671d1156fe07b8316ab7b19c41a555bb8ace52b2adcc32b17d956de3d287b2ab6b07540d455b38a0a128aad8d31707414ee61aa93b8ab5f0b24a5d55ad865656ae18e890ca6974d2c1ce53c1a7822372ac9d5930c4156a63128e708bb30f342ec46218b4618ac31055a78aba163aad2d4d90d5a1a1c67c55a3822a505aad0c7990ff25362acfc4671dc5567631387e0ab370c746bc5599862e0e42acbcad306be331a679cd1b0d9233caacacad706be332a9e2c6b72789564e3e187caab2319ec33e8ce8ab1f18a4a2d558d9d9a562e1958df295db0d541b18aecab130c846bc55578ba247129eec6b927b9553627686b2aa6b0d541b18af0aa4b1adc3c287f129b153e6569835919694f169e293d4a9ef0d8c1ad8b00a76b4ed465583591589537619689d695a32b441af8cc490a3214446e835f109921461b1835b10a151ae27b8e50a5e30c846ad4d119a36345c6888cf308ce49123f4c3710fd24bc436354658f8e4f52a2cc35506c60d6c5755443854e1902659c6bd0d7232caa19c8dd11f64f0619288d6a76b0d7c1a98ac2a6fb0c94654535b99660d6456852d58d6e1ae468d42638516098a36fc1cb0dbd48260699208a0030a2ca7c4fe7a0023f9a94fc0db2865) (ReplayFast.packedGroup 6 0x1f347548ed31bea217c76285a90fa60c746bd47d385ae1a7cb6186791d1a11e4b1347bf85ae5b522a1c36d1ada150c6b247878a4e5bb238dc6270c32197c363442d86f6508c350966a83771adc35d8eba811f1efcb73842d075a0efc047867f081a532420f841b08921e1c48081bb146e1c6c6478e4308ca3a4a38dc40d0cfe5b9c0dd81150d6e591c38d478798fa3b3c58e8e310d6e593a2e9c6bb2d45151e7018de91bf65732216c7bf2dce023c33f840d0ba6227c4808a370a8e1c6c6478b271dca390c08a842d0f0e1e243ca87e5282e1994af4471badce19fc20686b7100e200c3ca878b0e36217408a8b01282e5a1c3e98d4b1c36497c18f8a4690bb2c241e081ba8e375b9c33f86b70f0a1f6c401871b100e1e54b1a885d022a505c5874b1b86ce53f2587c1b7037a0644a048c690122386a580cc8d1c8210b623280910859217655c8b01164a2c2415884650ca6188c3148dff1641151eb73867f081a14142a38c8f164e390c08a8465012210b43c387890f2a53043f24547adce19fc35b9525100e200c19086070f2a1c6cb2196410a8e045424e84790a9606440db454790ba151a51bc67f2dce322c7718b231c7e1adc04888030f16118421649019ce6317473b8e11161e1adc2328091120125461588652913f1efcb73867f081a3b2c63e8ecf163a1adc401878b1c6202444a845d38f7e5b9c047840d242e107420f80b90192112422a8031003e02540d4813f28423bc444f91d52ca2174c73b8ebb146e3b9244fc40d0d4a2c6c44f5421adce19fc7318ea718fa2c7471886bb08fa045404888071f8a3f1c3ca83e309394d7e740925f14d928de33f840d0d7611f440388012dea1e543d295b924be572c27695f88f9f18142e347bf811e1efc20bc4170f9d1efe047867f081a485c3df8a37083a107c06580c908921154019826d23aa508c77885d31cee3aec6478ee508fa0d84a1045d38cfe1adc9af95e708ca50a41b08c73191a306c23e85572b9637fc164868f2306469c3d48c850ba61f0aa14c6b70fa70f043e9535f8d6e19fc62e935f06c24b12778c67f19160d8477851d5a42e19fc20696ef1de2475473b8ebb1dca11f4a10d4f12de94756b77867f0d6e20048e1935f2be637fc8ea535f9cea37fc735524585ae1a6cb6a51d5adde19fc35b88010f0a470c3d287db1cd64754ae58eaf1bd218a415884670ca539ae72d84811cd53bc67398eb72be23b8a51bc08f0f7e28dc58dc40d083a107c065803304da508cb2f86a50642356cb448d70946f023c3df86a5081a227e1958dd11bd25a2470147bfa42e19fc2068e631d4e31f435d847d06c24d7c4038e8b0f2a1efc44f8ecd0d3213842768521093a044c53b489f881a3a9c1b0867f0d7620043d293b30322562c41ed6512b111efe1dc841e8f1b00d416e956483772c245938b230d6e1f4a0d1c69f2cd9023e0dd808f12965b9c242854b032219fc2068bdb03460efc1d69635083611b451b84550f1a3b947218c8f164e567cb7494288f1b1adc3e98e41107a37fc2338e1b248a38e20d1c08f129612142a581bb17b65b9c0d181912c8219fc25984ad021658d43c687bf1dca390c7718c8f164e146429384650122058474e846d20323f8426090108f7f1adc3df88030e361eec0db84ed16122c9423285190b1a157458d47bf89da3b8444f85190e3a3a643df95a6913f06dc59141bb811e252cb7384850a96064433f840d0376227c1df94c908da28dc5718e43191e2c9cacf8e938fa602447784ae38a1e2b8a51bce3f19163b8c59186b708c2535a44fc08f1296590424284b306560c841968e93026e28dc511889f28453a4e256818909652b8e3069524811f2b8c04749ab875a107a047d217081a5bf420e841f019610cc224845500660ee433f808f1d6e3ae46398ebb1bfe20f41b086b71d5e3a0441cc8010d1618a42ae9420811f09b433f9705011e0d846278c8d191e578c232855710723212047c6bb1002470c3d291b7011e37fc41e8e931d3a12062ab95e0811f1aec401878b10021e9464689ab1c823b94232855729a24f2c21691210cc2120404780910dbe202ab82c67f19163b841b0883d2dea11fc74c5703890620f2b80c4c32dff1e843d456fda42e19fc2068ea718fa3b341b0841f077220f4745935f88fe1aec76788030ace4d7ab7dc1912ca15be6a11837b024e1c44259866f11e55bde34186891b0d5bd635d88030f5a46dca688e9c95c75bd433f840d2c86107420f80cb006609b4a118321065a352c60d8d851ae2288c23283610d76200c3c587ad085a46dc0488d67249e2b8a976cc8b25da323ab7ad58b083a107c065803304da508cac456f3a2ea460c1f38fa4ade3155c40556ef86b60d8461e56ed824e12d2b75cd79063e29dab74c10b021e4fc42938a84adcf0d8cb72c3611571151e590854715c506ee7678e31163a31f435b81baadc711fc29d56e186c230eab6fc361187120f628c883cadbb1574b5456db86c22af2b6cc5572d4d5b5e0938530adab59ac1a456d38aae2462b65c68f2d955b461ad8361188116c634f85b10cf1592eb258df6ad9f01440708094ad9b159c2ab8e8ead8319cc33796c0ad970db44054cc399860d746024cc198060d7466056c9869e0d2cb63c2a504d94df69be8ccaad8b11842c656c385ae5392b60c24f0c054efe33d93bead7f)) (q (ReplayFast.packedGroup 6 0x2a06232925093f73904af18e388d57155c7708d371d3211fc97a86c903220d9c922834b1b0a19dc91884ad0a4e2a02209c08f08261aac1b08c7318ea3124313846527963194927832d13f54f2e2ae84f91de35434a8e46ab8d6e19fc77893cb0c4e1aac919542189f2144ca1046ab8d6e19fc2ae832d284211943f280dd0c9e1aaca2054219c2e493c52053cb8d6e19fc40187bb27963a0c2ae84f90b1d4f2e927832d14dd48ce962951c9de319fc5718eb688271a0c2ab923306b60d847788413244a48cc1b08c51081e2c8c0d18668a663155c628840f08da4c8e2309192882730cc20784129de33bc491952918d0618a43039228a467155c35b867f1002470ca8e92330c3e189c2078ba8a467155c35b867f065a590c0fb9251148e11945404ef186c24bb274ac6292451319e20796a8811f2f840478bcc963b0c7c0fb8a6a92830c746b6493f88c6194a463c37b11e5231633985ad0b5658ac259408f811e009c2a08b1d08da24fc1b088c518fe231c6408c4b23aa103c2318c670ace464a49fcb1d011e150435b867f1de2189c3f288010f9a470c3d286671c6a24fc4a08e9523ab0f1c1e284832e0614649ed812121b21a648e6c03505ba19e286cc5ad0b524c4a778c6b70cfe38cc768840f0fca16fc3e6885f1d8f49047624b1d811e150444f836118fe32046258d37081e2c7244fc6b70cfe227c31387e510021f348e187a50cce38d469b8e959c32159cac346678c4e103c8e6871b0c3209741b38667069a06448e44a359b7e564c6a3489f8d6e38cc768840f1a6e200474687a5113d150651a83bf0a820d8463f8c4b0c4e103c231860d085656143274e93aca2508c0c8825d0cb5376e35b840f278a1f94400825d0f9a470c1a483670e3528d62a0835b06c230e4190832d18325be44fe45418d061adc33f8a3506420cb43f288010f9a470c3d28ddb0c4e5474363856706ce3a4c6a3840f0a813a4ea11825d0e22473447986a11c31376e0fb8a78946b1adc33f832d065628d46fa924f0c4e20046ed91c30ace5472047c6b70cfe3b2c63e8ea706c2150c766808f077e38c4236846329aa16fc2e28e9321b2159c93a8e8a9d270d8433f827b27f21abc30486971d853a2616f8678811f31f41b086b70cfe34dc74585670d1a11fc0478df32d0e35e416488011016474c8e187a506ce1684af086c50a7a3b0c31181910c1e1a5c2fd87110699023e69b8e8b0d1a159c35b880123862464405808f1af134de24185190959150e7658c7d06c219fc30685432a492c9e31486070c9d29deb258321065634da51bc24f10bb17fc2fd863d88b20f5a2a1d5ad0a2a493c53b40278116009c229863d0b060ee606381e72465009e1708026870b16a43078a36811f0d9c9224027811e10344a59217004e150c1c2885d2e06107420f80c908921154019801f07720eec1d68dff2c5a12ccb58852726e62c9c6498c7918da5a4462a855508ca425a593cb2318ca5b746384b238aae3eacb548c8690bb0e144a58b23192a2c9c42e9698964f513464a4b23870a150c4a5808f164631dc998885d2d392c8e4a5840d1f563244209885d0cd30c8460e44139f5619fc61f835b0c3d0e162a1894b242e023c35c867f081a0d841c284132e06107422a8dff0cd21f9440087cd0f4a2c8a334c6b90c3e1f9440087cd2386217c7588d6f1cfe189c34796848827023c2a1838506c2252c35c867f081a19a43f288010f9a1e9420991b7164d104e4a59217081a31a4a67841d083e032401883b9075a12cc093815f1d120c7c2094e899ad654f46c14c699b163b9c7508327249e2a22593cec116130c846bb466986c21ae433f840d0fca1afc3e680dd0e8a187c5848627278a186420f85a10cd20ee41d684b302160b9c11982730b8e1814328461f8d7220043d287e50f9a155c9e594d10322199c330861f10162c8612e96be961335cc1908ebc870b0d844a592170d7219fc2068b092e0649141b383852bee37fc3f288010f9a470c3d28b2116472c8ca678eb5236e3a5a591cebf236e3a82590d2910d921c6c74a4b0990ba0b5c1b086b90cfe103420e841f019600cc1dc83bb04da58e433c96c306921a041b387e510021f343d28b092c660cac77394cf1dbd2c26948880b0aae4c8a2a1c94b242e023c206854310ba2c2460c8c6f18fe320c1908c812e062c766338b0f88fe159c162853a9613252c047854310ba485c35c867f081a0d843f288010f9a470c3d28b092e06578c5878ed3299e3b22587c85f0a8257547528e890d1e159c3624b0996121ae433f88010f4a470c3f287cd081a15041908bde8a8335ec2a08d6c96133b54580c3211afd088e111823e92030cb450f485da8461074b49841e8fa70c846bd45439296009c35c867f081a1f4c61c8c7f19060d6c20f8033003e0ee41dd962d0fca200442e85190f9a470c3d296b10a851f4e4a586b90cfe10341b087e510021f348e187a50fa624046f28df90a83189c9ea871b0c3209741b38667069a06442a04901881a1ae41b0867f0fca1f344a587d310021e948e1921710ba5c0c480854317c128de6ff85ff08aa0aac3204543a7aa1c6c12e83672d1e150a480c40d299e49141b383850e3657dc6ff8ec890bb0c7442e489f88fe589a42ec6b90cfe1f943e6840d083e0ee41958ec72c7235f23e9c3610d7219fc40087a50fca) (q (ReplayFast.packedGroup 6 0x11843c6c3610a8314449564413811e009c355857d249e154c20985411d523aac53586270a2a18348e245418826023c01386ab077e1adc2a0842c8d570f1c1e2857d0906154c8fd85930a3212bc0908543006a089405d85828a870b742d68678885b19fc7688e351902103c1b08463251e10aa209c08f004e0f1c1e286b70afa120c2a9867f0826264c7658c7d132e47ec28c8361095e200409091c30f1a57847614027804e023c2be8483096e154c69b84ad099e13442a188370d5629bc63b8ebd06c210b2355c89f0d560d846298c91117f103c7d5489f896604c4090868325da0d849e5840f1f562c8c46588cd0b520ef48e648378a86023c2be8d37179a150444f83611901150e047857d1a6e104c9188eb9191a0d8435544138a863b32047c413011e19fc3a281a3106e263c75d8c791c5a3b044c691d50d720d842308e8709ee510241bc67f106e22fc461836111a2325446a91d509ee31b2461c6bb077e1f943c4894309ee230a45fc9b3135e3b948ea84f71d3920de33f883706c223446478c9518aa235420791d508c222fa41bc6bb077e1f9440187890f7620dc49d89431187230c4a9894f23aa38824a1c8c31c9120de4d989af1dca390c8ea8461106d068e3a281a31c5a3b0469b8e871d7e11943c38a7309f63aec35c867f18f20d84a2041a38cfe068c27684ad096a120c0938943130a0d8463684fb1409261627684ad090611e44c2851114d126162aa84fb23b229324a1ce9d09f62a120d1c1a306c2323c64a8c9318aa34dc232840f117f261463641a38d7619fc3f288030f9a1eec45f89fb1276250c20781a31a6e3a84a6795e31d2d068e7738ea3299e493c76f8a8b03462c2618f8d8c93f71aec33f87e50f9a24ec4a1840f13f634dc6f18c6d1d420ac423294cf27f23a5c302924093f7513477349439c9234dc710493b8d761554a5148bf9dca3b8c7218d3708ca20de74e85550b191d160138745106e143c23688bf06c2324c63c8c5508ca103c8c884ab05c6412245fc50f0d7219fc45f963b1c5922fe33f86b90fca1e241df88bf1276230c4a148bf877e22fc4fd85b91b8e3884b6183251aa127ee35c867f0fca1e24461c40f08c210aa45fc47f118520de3a288bf106e0d846498c7918aa1194207898518da493c1968a04930b1554b0d91b6906f22fc35c867f100e1fcc41b8ebf2c0e3ad4b0881a3161120de45f86b9106e24ec4a1840f1d2625fe33f86a5289a31a24a1ce21249e24f61968a4c92771ae433f88010f4a155497a847f23b2064419096511aa120de41b84b308f2120c461832b1bc5230e33f8555065647646e348bf89da13e428984ad096a120c0938a6891730d6c1b08c42906f049cb0947459d7606ec33f8c8f06c2200c3dd88070fe6390c77184650a1e581c2c6860d1db2155435685a91d3a5b0cb7b44138e8a023c013867f0826250c23688b91276118441b835b06c2230c61b88bf18ee31d4b4391d50c4e305c632868f0aba25fa41bc93b08c21adc3f280dd130a13dc49e86270c9e181427685110c12261c4fd88c9249e20dc8ea49fba3e639fa4c3ca71249e3a1249ec9871279261649d846112931adca20493d930a3af48ea8e8292770f1c1e28e2b1c5224ec49e91d50c4e119c70b855d09ee469c8cf863b094a16a434b88bd9d121e3245cc67f0aae25241b093311f56189c2078c53117a22e48ea8467188e260e346897f89ee2536a8686c49293155c35b87e5100e2004401861f0f9a1e848e187a50f76103c4bf924509ee25344a48e4523aa38724bfc5572d4e1634233894d1292391471d91d51c3a1a3423f86c50986188c1e58dfe928f1444a20494388261d1435b808f0cfe250c75c8eb71c4e31cc4bf898323aa11941b08e811006157427b929692871adc33f855713f6200c3dd894308c249424a1ce3f128e250c720846723aa163427b8e1a94df5084537836118ea189c232850f280129be35b867f10061eec53784610a1e1632537c50f0aba1adc33f832d14de5136232944094df29bc9278e82a84338a4a10862708ce5006306953f29b14f2e9128c50a5db155c35b867f10061eec287858ea46319fc2878ded1d6e31cc1b08ae29bdb1adc33f855725da0d84a514d758b4618aca13945a8e8b104c04792310e8a0d6c1b08c73186e31dcb438d37182e319463a868f1892157431386c508ca206491487bb0c0a163427695828e8b48c420986b7011e19fc9e5944d0c4e10b42ae868d256d10b633f944d0c4e1adc2168d371c2e319423287e5100203748e1864f0ca6181415782b128023762216c67f18ee262c4c48e2b1d0a1f9435f8465090603743a286530966193c158810b026218146f688c50b8e10b411996531ae9513635b8eb91c4e34dc400880308ca3a048e187bb0aba57842c68eaf09da50a630791f2a7971adc33f8eb71d7a34dc4008e8323861574b5395e31d6148c620986b7011e009c33f85570d560d6c1b089fb2662189c7d5840f18a630cc69b9687188e304c346847f05921b1440988150fce1e842d19231189a27d434b94c493f70d846458c8d189e1194af1863b190a18a423691a68d57155c35b867f0fca20043e691c30f4a1aac30f96a7081e27ec922c6270d8a1b2c32f866106ce186c29e825d2d1d27ee72295e31c751aae35b867f10021e948e188070f42155c35595e113f6) (ReplayFast.packedGroup 6 0x3b0475c8c771d660d84a344e6b9ce639ac73b4c69864214146344e8186422db2726c6750b5a5b2270dc50f1b9924f609e893c9a233aac23e8e66894312847334c7598ea34342818ce898eb143c2848ce098d314246ab4c67930e27ee5ba831d1739261e195832116c523e619589da91eb29ec2818a58877302ec1dc48e388a616121c2c8e30a06143c1c248ef8c1a27aa134c025046209a406648e391de142447148ef9c9a13f473348ed87ae17f2475c08700565b22471c4f11d1d0e1627b8e5480eb05841884027858a01d4477846d078a27ec20f83c7004e0e14241924f0a32232434c8543130e23b447c88f511c6209447584670a22103c8c8438580ea23bc23689fb078e0f14013857d18ea0e1470b84670b26319c13e919f094a12ac4a7904b130e00bc2d685432d621a5c0b1863b07b6425c0b691a725523442633c127135f149c257866f298923be162807513f626ba476c8ef11da261a4fdc485129606842a784530f1926be013807513f60f1420f8c67249e31a42dc96c30a1e26ba634cc690825319e4fd846d0afa31d470b8c671c36119c2c687b70fe61834ad24cbf9a36155c67f4c698a2a282a633c50f09ee33da603d2f50aaa586a600cbfd06ba32ea537cc0106ba32fa504c5a30c4a186a4c9c6bb0d7233fa29fc58d2b6e14fa3c3c4ad2dae12ca03ac02700ea1214a46894b034212b425985530a9e0ee427681310266114c2c28d3709a2150cb64867505ae104c3c38605047e171a3c3c78708ce22f44c98d21194e265e313868f2451264e4cb88cd919a32a245ecd192dee48923c3ccd71a3a22f468f44139a1a29bc603407580ea0b16168813305d901d616287871a6e009c63a807504fb144427b8a0880eb31a416280271a6e31d470b92d50f0e104c2368993096604c41c2846722ea163478383e507fe1ed48c18fa50f0a485c03a807301ce464c80c913f084e09f45fe43859c2e319c70d8697242e0e124c9ce17090e107c4c98e1b99ae340468b8cc5881e4c8a634c027058a34dc63a8e17082611b46628c6908ce469270bc8c51a0a155467c4cc598ea183c4c98c6799ea335c6808d171a3e344c2aa8c6698d333d466b8d011a3e159c23091a4918b15742ab8cec858b009c1628483249e12b425984ed026627ec46289af98d218344d78a0e98d331a460348c589060b5c35096c30a86231404396c898d3331463496250c4e53648e287f70aae03746678cf388c2193a662ccd71a02347c2ab88bd917a5362634cd172dee346c9758cfe980f33446848d0f1a16189ca6c8b0988c654fa462c483096604c409085ad0b56231411280c10b0654ea4d9cccb06ba303249dcc0706ba3312162c93b024e31a416249af864e3292162c93b024e0b144d9499396a62d345af88bf16b10b16013893b024e04cc4fd8993058a2c240c8860506960d9c4d74c7599f633bc6688d091a1e342c587c40f161d31a633b89b2988f103c30f4c4396960d745954b098ce60b142e381912439264e4c98a0b0a0233ba4d7c9fb135e56943f887ef0f4e470c6798b092b3a341466d949719f12c2667a86c91a3d2a1e604835d198d0b1649d8479004e04cc1628b5b16b22d4c5a68b5f081e536a4c9c51309f22822162ccfb19de33446848d0f1a16264c20785670589264e67d8cd12392342249dc4b5127614c249ec93d03b20d2a49dc1f7096619dc49d8191096a13b40138a872492264c68e8d191a06336420795ee93274b5423c867b13261fc4ad28a8b8c1a2d6a543d249135e3434537c60d1a1527ee68c8d0319b2103cafe49b38a6212b24d7ccfb19de34246878d0d29ee342a4cbc6272389264e3d3878513260d746628cbb239232fa4c9cc0717fa4724600498f810e02241a6498792fe00d40ce96c8930b145427e8a5e885b10b4755497f85ba0b7c01a494f810e02140e2494d93b60c7c5b1494388ce46f249ec1c501be083a49dc127038a5b240fa801d012d240635d86b91d71235614d826c913f1a1c3448d64906f0d6cb6f46ab8d7235b46a3854190021e948e44027804e1214a46894b0342154c2a784530772161425b924f0f1a34dc25684ed09a2150cb6482d70a821aac41b8b09151520de41b86b9113e0d846498c21119b1a24912489f92fe24f23a2c321121d150635b8027090a06842a7894b08a61e34a4683b90b0a12b426885432d920b5c2768d37249e154c3a2889f118623341b085411922307c23288d18c4e1a3c4a648cd8d6e19fc46694a72d7a292a466ca87063e3622461c67f1dc23904646846506c24ab244fd6c905ae1a0c41b889f06c24f2c46188cb8c4e119477848c3983a0c9c50048bd88c2488a44fc67f06420cb45718a24906f0c841968a228e8b009c4a584850342153c229948d077216143c68d37249e1d123c6c3ad08351d1625684d10a865b2416b808f14f60c7c6be41a38c4e5472047c3211201009e0478027082619fc3c68745034632547608ee5077e0d8435d928f12851e360478027082615f492786ab94fa0cb476a44138afa1aac69b40278d6e023c2be924f096e154c33f80270d56104c41b889f0a8222f42308c770f1a261a45ec67f081e187c7d583611921150633f8c53149639141b091af0a81227e1e383c509061a0c53792ed06c24f2c2078fab1646232c46685a90d3a22f241bc6b70cfe48c47208c8d1506))))) (q (q (q (ReplayFast.packedGroup 6 0x19a40d18c0b1a1a5644160835d1991068e2098027002a068433484170aa61f4cb28883d0a0a230c45e88cd034620643dd84670b1922f6b2888bc918706847268cd71a3e230c40c87bb2d89230e68b926b2d4e54741b388cb1a2520f62a98ceb1636339a3e9c5532b221f4c4d9893b18022a1c232948b03451f4e96a87d30a0a528a3e9d2d519ca33ac4a38ce68827009c3348c75082619a6013801503422674b2884170aa619a441e87d306c232346298c951922307c232948b1a051f4e68d867f034239343e987851026230c6108cfd1a062a047244d038c4e1a3c3624cfd9502353a610cee71b121f5cb53868f06ce3b6c36288cb869a0d2c31187110cee19c430196350a9d230e68d850311851f4e68d8e751cf2357c3e98e7c907b346c33f8c811d9a3b446be8ed506c21f4e3478627256d19a601380150342267420b85532ca21f4c41e836119fa1414b2e86690642304c4658c2099fb154c6318c5f16371a0c912483d8342594433f8027107a141458d86b929452c6e28281a12ca219fc58d83211b0e352c35b944c96370c846c2483d8cfe4bc435c87851026582c0d196668fa700540d0899d2ca21f4c1b0969e8fa700540d08027133a59443e9867f082e154c41e86b90f0a204c0d18b00933b19fc4ce96d116360b060138015082e154c67e8d1b0f0a1ed41608dc51c0a119473942c19a36154c1608d031502344268dc6b70d723b92688ce491a9e0db46884d039dce5b2c6c442c1804e33f40d083b90aa6393416b834f06965b241b382a5003a29c40858d031a22119468d84ef1a823a8c74d84730b0a31ac31380b908b60ac416091429a83122c35085429a3716343da8793298534467208e490d72189c3c288130d95340e773940d10163a7c340848b0cf133f673a8c611c2639f46ea8e790d720ac4232862729012c6e4ce96d10cfe3b346fb86b90f0a204c01380151da23b340d084171daa154c31389190d962c6c6be4c7788a6106a634c3c1244126760138015082e154c8ea899d0a0a31a445c832b1c06371c70383c10d7249149124c698d060cac6348361244a30fa20bc1a1082e1532634c32b0d6e19fc634944d173531a65718dc294df1ae43c2499da3aa142441b96950cfe5494195860d1be926661a6825d0c35264e59394472c0d251e31392328f57066c6f3478b833638923c4c22111a918862d485c68b4f109432945a588fa188412e87aa833751a431585a3284d005600a802716aa31d40cd8b53169a10be23e83c108c20104aa8840f0f2632fc9e8419ba5d600560cd8014885b11f4207850300830f04230849b08561e243cb4015804e10b400a804106c210bc63b8c8d18a6325423e840f0a060f04ae1442f86c25a74282836108fa10bc2d28c8f0782118420796a08b4b11f428285572bea1edcb62442f86c25662020c1bb0cfe01042178e2b0a73140cb1d442f8cfe20048e188030f5a4bb421784a18a060f042e9442f8cfe39047248d4f0c3e1a3c2ab82c90a72043630986c4808306ec1908b6b0cfe200c3dd85050642174c1e08d512a4a155c1fb858c802b009c21681b1002a0d84b4f8c80802b06ec33f833910061e2c3cc87ad132635f471a8ed5133a26646888eab1d9a251c16483c10d1e47648e9840f085e12840e685a70b4a010408681950e1e00524c9c1bb18d219fc40187990642351c9448d6c885b10b44c98d550642397a4c9c99306c2598c63049938cfe264c73a8db91c25264e33f8d410642356c6238d60885b59f4733419b804e10b463a92eb247e56444c98cfd033629ba67ed591132633f43d48d1b032259444d9893b1802103cae54cfdab22264c3ca955103360f04600499393260b5c40187850f321eb43f893cb19fa340a9e5c47d1a361274998c19102164a5eb64801d14e133f666783c124de51dc94b8cfc9a3737449d98cdb081e346a91fccd119f6342420783c10ba648fcb7d8cc0a5d7009c479cccd19be339420795de885b23cc2164ef188c239ce281858c928f38d46888eab23923b32216c19b004e4bac480867f05ae5b444018799085a39cc38889471c9a4874b64801d00660f242e386051de211f4538810b0a061272538c1c501be025a4a3c90110061eb43cc82d703220d1c9768e2b08c20f044a3922114e23a140ad95489ce719fc48088030f5a0b5c1a7834903220d9c9768e2b1ce60f04281923108f251da976cdd1276639242078ee4885b240471a8ecd078210b2975c67f1cbe399c73a8c611c260d846dcc40f0c3e39f2479cdb90337508c3889651033a066c1bd88f306221a840fb8160a553315463c928f88fa4722911c6270c9d37b600e80330791372e35d86b91d4d36e633f82d7004e06ec6dc92231002470c1958dcb0a0a4a3c9548ded0782371a954c3c11b7937b634185052c1e155c6f6840f0d8a189c6e1528fa8ee4a3c94bc47924614a3e3c285d30fe249bc6f352458cc251da918c5a9286d488e45c836106b620dcb778c33186e103cb4d41bb8d7206ea6e9c5532d4d374623e947c9b9719fcac68df91bea36fc6ed8de49b7319fcb2b832b1ba637446e58dd71bb636e28fdc3c11c4d4756013964ca39b5b44664835d181545d628588f4a0972d1c1928b4aa0331a3c3634ef1920219fc7608eb918ee3af4313846706c25222759c50f1cd13a4e16e83489d13140c6be4e738cfe) (ReplayFast.packedGroup 6 0x305c49f8d728c3f187c2ab840f2d4e370448c8d488337009c16b88c30322066a360ce2d1d7e3ad463c8def08ca18944a8419b837620043e387850fb61b040cd8ebf1d6a31e449f8dee83371e2c3d5846103363ac4638862712a11b060dd88030f5a1e1440987db0f861b0446588cd251e38f449f8c548f87187c2ab8dd1081e5a9c70746c19ce239ec30487c289030a0413f85cb0901197e33f85570d6613b4a5145cba482068a240c027037619fc32f87850fb6204c73584811c06323c7718e431db23aec6c382b108ca1a4c23e86550ca6172caaa448189021b0418e8de88d83155c360465f804e19fc461819103761e1440187db10261eb473589411ba23b8c76c86090cbd250675b8eaf1bd231cc49fc60912850a0613f81a3004e1814307828106c20d6c45c96ef187e30ec31384670d1648a42a98557082e30da140c1a3004e0a040d084170a8e0ee4355c83d0cee19c416f854f08a6161420d801f14e2497409e428185021ae4302827f0cfe1e143ed86ab127e576c5cf8943168924fe35c867f0f0a1f6caed862708ce193a49ece151cc239c473d87d3881e533a355c0270502068c307860504fe19fc16b87d303221aaa3e9c6b910061eb43c287db0fa61f0c46588cd12864aa2466cdc7251e37ba465ce47251e3afa3e1c7c318c51f4e3e987c32cb231142078c56907b0d3ca01834a8fa71ae440087c710061eb40cd8dd1179d1f0e35c87850fb61f0c7388dd71cf618942d247c38d7220043e387850fb6066cae98e6d1b9e169615886508503068c15e860f0c0a09fc33f802708da0a0420b85530f86151c3c285a48f871adcacf8e03191e3b8c1588ef88b4b1f6c40987c28a8f0684726802703460b5c34d96b12d92124c00e86b1252e062409e4281834611b4307860504fe19fc01381bb0f0a204c73585a503221aac3ed865f10260a0431d86c10902154c2ab836d0a8e3ada355ce4d0346009c16b869b2d92007435547c38cbe1b06360868f123237ec36246c19b0a57846c0428190260a046398c3d191e5b4c60d428190261f6c14084810d1e1f5c36385571bf6250c75b44819ae236142408d808d570b5c1a796c92d621c440178033062e24f40ad84948b4b06ec3c288030fb61eb42d2865f8502323a2d2cdd117a10a06acf8e03237a3b8a13fcbe103461b0413f96870cfe009c3e9883d05020d846258c5918fe3064164868f0b4a31bc20b85531a06205432f86b70b465aa43e1840d1195169633f840f0b4a197e9208c7a8503009c0d186c104fe1f4c41e86b72d0e19fc3c288031002204c3d687c70502189c3558667119a105c2a9865e919b1adc33f8785102635b434786c70d5e0d9cade46ab804e068c360827f0fa620f414086270d6e19fc3c288132d0e38346a3868f1a061b1c2a98367082e0d34711825d0d5614dc9e242818d6e19fc0d188010f8e1e1440986c10fa620f49208280919711e42a7483d8d6e19fc63e8ecb06c21e1440986af0ce21a5c1a58ec306ce563a3e9c7d306c22cea3e0c7c10fb11f4e0d1860f0c0a1adc33f878510021f6c40987c717b65754140864f0e73118c5d24281804e0a047628dd3082d09fe360867f004e20dc13f8df91c6e3b3c64186b90f0a1f6c7698739063a230c6bf47398c0a104e23191bc84ff20dc360867f0346009c35b827f08261e1440388031002204c3ca87ad0f8e1ce420b85532d4e3b1c313865f8d8a1b2c32f836713311ce601387390fa6189c4618a350cce20f2461ce4d05ae217e90e96c91bda171a3e9cea91c660a0434b86b309da4a2239cce0d1cca199c72b44138d6e068c01386050c1e1e1440188010fb6204c3d687c70826105c2a996a717b1104eaea82810ca21f4c625866718dd0a067548e331d8a103c42f427f8d6e20dc3608e4d0cfe068c0138c7d1c6237cc3c286bf100e204c39c87951d960ac4461827f082e154caf089191d8635e434b82d706965b241b384130d9509fe63e8df31d960ac40138e63106e393433f8ea708fa232c12e827f050208cc04685c7077e52640e248cb9be60d3c16b959a9187181445ec46327f11f4e1588b948d8319fc0d18027032206846e586c12d0e22f446187d306c2312c6418c6f1832103c16485a52bc631ea3e9c1910cfe200c3d687d30d562c746b646ab8cfe200c3d688070f2a11f48e486ab0a7a0b242b394bb1c3238bc34c925f0c1e553446548c38cfe31641b087851006200440987ad0f8e230a45ecdcb0cfe398c7538c7d1d9e11f41b088030f5a14f42b38e8b24be5baa360c1a11b96064433f81a3004e20dc3c2880310021f6c40987ad0f8e22f446187d30d8223346378de51d52388c1588627127d233634d82d70cfe11f48e4819b25de38ba3e9ce37251e3ab2360c8370d8225046f246c18cfe200c3d68785102611f49d991c90a7a1aac6df8a350d821f4a465c47d239212740898a429187395c7068e690cce399245ec8370cfe372c40187ad1cc63a9c7678df308fa14f4acd8df318fa19fc41b8dcb1c623b2c15887850fb60b5c49f8ecb1d4e159c74586230c523b0c30792311bfe132c8f9483d9bca564c6b647d38c265552209c6230c523b0c307824f0bf50b063ed87d90f92470c9ea94250e35068e00a81a1004e19a40d18d1d1a1a33642328d191a42105c2a982c12ca2329c68188190f7631d42c642c1804e)) (q (ReplayFast.packedGroup 6 0x23465af832116ed23366c583271511232e9be8321065634fa45cc8b9136523166908e09063a363242fc6a124e120deb258d0c8fb31e743f747d38d1e1a54748442ba77a10aa3e5d49b0fb11f0e28c86b28f5b1a3423f856725c6492a3d5c83719811ea66b1831f14b91e96a08924a8f17155426147838d560d8446246c18aae157474146ab8aae4cca334c1270a4e12ba333c5570aba297230fc94d06520c744eb45d38c564b022a3c06d265514fe1db83de882f13b424e43b989ca139c22b858284ff0c745ca41a385561ba2013c6950989005629f8015034606840138417077209fc2a386aa85bf4a74273427f804e105c0d181a11c9a174c34c925f091615e433c854f05be09fa2e9c1a10772009c2c284530a9e07dc33794a08a7f00540d086688a7312348ed44a18206058a217c7d30b1909d6a82858e821b0ac41ae948080830ac45c9401584ea2f440868275008200545f7802717b6187c5db410d84ea01040138e751dca3ae47668557021909d613a842f17ae2f342878ba317a611843139400885f09d40208bd48583123433c427584ea2f8413a8027175a10b45de4275808209d400a802705822ecc168847d0a1212843d487cb102a2e943338bdc85831a0c01385570c3e48945dc4275808200541688027085e38d46408e67078219f4768840f08c6189c6ed82c10856194c3c1827528c910be16885d311d6009c29c8e13081e14fc3d58191033a10ba29cc2d10d82140c29c87b48d83155c281842d0d2716342338e448c3f155c23e82d10a0a12843d488151ba249ac0c883672ae912863ca84a08a7f18147d58e790a1e53643f996b2821b0434720453988fa1e4c3d3849d26623742217c557081e1184b54853f070a143c2178e6e894314e424e442f8b521a74aa28679091a187a020c041004e1284302860f0cd623cc2178cd11a1233ec6858d0f081e59a42318d070fb2193a217c42f197e33540868cfe885f2d4c349842f19b51a4eae78557085e334c66b868b283919ae16885c105d519a6168921d2401197e3d2853c8c3f0f248ed85c68ba704bc11e82ee8b97140c9e992208a73042c17644a18082009c25085391a1e33446708cfb0782172c27696752b8d172e68495510f2e1e443e691c30f4a199c685453990aa14e466d8c9b199e333466a85570a06335c23388d08a7314e42178ce5081e4904b57442f8a0610ba29ccd0519be0f0423085032a2a33b446292552441128692c819b8d5e1ad434c852c8083009c1708669033601040d085ca84ff106c00f813d14e1010629c802705c209fc2508361008231cc62e8c8f0aae04361e084610a064954aa84041894214e401382e10cd2066c13f83610082318c62b8557081e5aa49208c5a808310b41b081bb10aa19fc60b8c790d1e0b24020951518c9010628183c108f657242ae866b0082206408644a18a72009c1708669033609fc30f85d3037619fc2508e771cb620043c2855708c21e943da92f50b1a39442769674894312840dd867f1d7647ec281880710065954ae4811326bd187e01382e10cd2066c2e5867f0376009c17086690a7220043d291c3033609fc0c892410c3e2ec43e18bbc8c3f19fc3c287b510021e94403928f0c3e3bc433f88010f8e470c2ae86af0ce21a646ba8e7e8c3f1e541e096552442044c743925f14e514e601382e10cd2066c13f8855037614e47218e111a96389c627868f06c2155c33f880b10020d9c3d28dd1032256f432f4539a48214e42e9c1910b9759843d545398376215433f853906c231146098c551892374423e868f059248e462645398cfe20043e388030f5a1e1440985390b9638b4b30878a8b9719fc40187ad0f0a204c23e87c32b5d14e670a87c31c15066e0d1819b2d0e09fc33f80270c0a183c23685cb0b7e18ec20b85530d2614e41b085d30c3e1194360885f19120f04312917890bf189c1e091788d83318c4cb8c148c3f324c62f96a5190d174e2308c8f1916306c2e98c848a731b0435c87850fb614e4232861f0c9e189cad445398d721e1440985391cf65a9c73646c188c21b0435b8f03078239da360c61f176d1a4e33f86c110be0d846098c51189a315431286932839217e36086b910be2e84233861e90bf1ae47238e3b258a5a9a360ce431c7238fc6a5868f283d172e3079687004e172c1b086c116651f4e3dd87e28d83181436087d3085a2ce23e9cc5718c6103c59146c188c2323c6398c8b183632142ab85d38d1e3a522e5c0270c1e181433f81bb0f0a1f6c40985cb0d82174c232864f0c4e18945f445d38cfe1f4c28185d28fa739ec6238e5c8ba7118433f87850f6a16343e983c10ba62f4a3e9ce7b0aae3972360c67f03761e1440985391cd5187e28194408b972e9c2e584670c9e189c3128e3c8b97391c71496d91c750a0653880550389066e0d180270502066c0d084170772172cb30883c8b9721540d1419b84fe066c1b0835b11725bbc61b8c33081e3eac61f419b8502172c0cd4481878251da0cdc48103760a0413f867f004e1e1440087db0f8e066c30f893d0d8211f43e98dfd063a360a3e9c67f10021f1c42f82c90fa5217e40087c729761f4e6c587d31aa11eae726885e8c3f19fc0cd81bb0f0a204c3ed861f119611b43d548cb9d6235bc6f388c38c4e564a3d5c63b0c561eac6f58dbd08ca18248d447abab26) (q (ReplayFast.packedGroup 6 0x34fa583cb072b2941f6146929ea0ab072c82a504b85fa473a778c6991de11c66b4b87189b571adc6d54db38d6e36ca0bec0f702f93ff634d89989feb00cca274feb8d7252ea2b2c0610ac90dde14c83768e8301843a04fe78d724fa2130c26124193eae25595269eeb0be4ab54f2d85161bd436a90009e4b175ca3192bf04953c6e39586e300e200141234f0380fe518277bc059243e04e2778c51d0d653b0e0968ec29db301641e44ec782ce3b1616a82ec9d87149425746078c0e4efa38bc47d0222127438b918a9d770a84a2b4eb38a12143c73146fb8df65362757c9df065a2d3a3ebc5570fad3aae06380c90c810f968728f8d07ca3eb2753c15d09ce37d42724d7d9abe35f249bc66f0ce20422421c843126e0ca447e4825865e0cac4124de1989a50ca6eacde11ba9098e069826294ef29dca9a483b8a1e145441d45f38be619e250ac36b14293a562a4854f275e07840664e898d3e17fa66acddb19a93a16242848924ed39f60ea92769cf30b6c93b4d0bad9a342c7554dc9a8f6372401a4df39be638221dec48d077937de16b885e85831a841604c3d9e3630f247cc32510e120be47c882e9983157495648f99bee23e46604d89847a3622739c1bf1cdf55d40ec883c9bc313c46f04e6d847e39ae10f885e9cd30b3ca1c4e6786a62fe2622c509188939862ba94089cbf143c5aa493d890624f272dcb4f07822d3272bc3c1197536ce35e86b91b6536ae35d86bd1b5539561e284870965136e34e84da9ca33f9c8848ff504f642e2709c08b1c253936726910f200a09e48644e4d9c9a09cc13d8ffc9c9b3fac13b90be9c7338e48cb4e3f86d60cfa71cd19b0d86457215dc0b1017a0aea718c29b04dd38be24594e291db30ec4764e2d853609aa712c1dd02c1388e792817502da3cd270dc1df24ed385e01790a8950f3a145438e9a9c270eb401a48f591ea143c7094e0d9c1a2d7a6cfc50f0a12367a709c5091765309e1b08355184d30361ab83551819384673e8ed51dca39242168ec09c1b0cb44f74e0b8966381633b82ec9c070c5c18981e302c114e66f38d7d0a71267605a899c9c0319fcac84dfb82b6217c9f08df9855209526fbc8f91695238e471854e9beb115c1ec4df39b6e0da46c64de989da138c1c24de7859e538a6edc50916cd374e19789ee86330c641884cfd864a2dda535ccfd14d537467ba913507ce44da1f2c3e51f2d373e24781089b93124c0cf8dc91b9731dc2a74dc98a92152c20d819f0449371e5ef8461175536268ed8d791b11344634f8d5f0cf1322e6458d109b870eac9894dc1875635e26a0cb7717160da45cf4b619a822d845b149858a1e261268bcd17172136feb268b4e9b7b44bc8668273222536e618b8d8f820619e26c4c11f05d936068c78fb1234935f635084da9af30b4c16a80349abf0b646af4c4d80d6030c6264d719902140c63044d989b235be266867898f31f649334c6d990631e42aa8c6c9abf0b6c01a4d5b9e7213047cd4d4186da0dc45bc4d3f85560952693d12722c60cec8594265852e099268cc0632a6d345e1958b509a2336641b88d3c9a1b11842ca4d0b8aba3a1247ad17511ea14447334c5198a22d524d0c9a1131a15544bb4a3392ca13bc4bb45018a0228ca684c6a1091e0b6c33c4d0788fe159c9334d03a37e00d409084ae99ff31d41958cd094e729cc2848eb299fb371c1e08dd699cb056c1884ccb824a0bc2591c6770625284e6658a131645332e51d8e09065a332a509c32b1425336e1b5836d1a4d33567448d5e99a333446ea85031bed33462848e1a94e739f42818ed494d738246fe8dd71bde4fb49374a2f86d228ba52fc9ef06522d7a333c66714d6159c52f4a6994e615545344ccf8aba155c5df46a38d4619e2666c059079204f416783b0905f2e7441789ec998320bc4ea4cbf973a2dd419189ec992b0cbc648c32513ad32366c783711a65322e1b6836b1a61321e5fa961716bd321630f8b4716960c8c4ea4c7b8d3631c207dc0fb01fa19e24d9c683136531ce30786970bfd31c616d831283eb076c2c241e983ea07a2637c32b0c1a2e6a632cbbb09e22f2262fcb5f2bb22e7a62dc0c90172083a62bce1716a923e619688f898a359245ca4a3988c228e2627cef727f1313603480c1071e0c4261ec6851d2d27ee4c389fa94730f04281917293f727ec5ae4987930e412a1bec37d26ed28ce51c8dd48a03140427985010a1a28ca61bc4fd19e928c627e8de28a0337242808a30986730f461b4c219866142c6104a399bc213d451c4c498a1214544fb4a558a12145452a4a4f8a1214545274c4789fa14544fc4c4589fa372261ec50b09e2298a61dc69d0bf530de72884ff14a930ce72a84ff14b130862788a669837420479683ed20f9305e18f89ec8a771a5423f840f0ace28d4b7f853a89c3139c9c384e0982b1a0c3438ea092775bbc49d4c13816e02d41c84c019c023462591d3dd1a412c7633886b096370eac1ed4a87881e387a51ac56714692a0635b86b91ced2976313944929b128d623f922e8bb318942ec4997932e23ea32fc65f100126ce346868f1ad1267605c8586933314a43584997ab5624d24a8c32f11b9150635c8540929b1a7433c85af8b5e558a4a3c1a10695250627e8cee927f4b7c262493d8d3a559229ec47d0fe21fbc3d391c32bda14f248cd4bf0fdd) (ReplayFast.packedGroup 6 0x24e40938317118e48cc432867723b22484858819313190926449824920f60cb418f89b924c645d2124c9a1018a03042c284850a96224c059806b0046049c0d3820d298a231c4dc832122e9084604f897711fe042c06280c10b0a0464449806b00d2008c00b8a3312ca04fc09e94170f261ed40fb81bf1272163c4d0854b063a19dc18b9174813f031406085851126008c00b809f027e04f4108855d107e164c4cd8069213a01ac881816905fa06fc0e190b1203a034401c92c68423008c00b809f027a04fc449811911ce092410886c48493164c4b98211865607dc493409f82321b4c4d08593013e239c4b98967021601ac034832b06420cb4493890710620c44463812706ce244c42b926b23161c54409409f8da626842c980c50182161408c8893016601ac0348023107e084404f8989043621040938861035208348bc8249097a440c85882fd03262434463891c849301a427b909c843713ec0b7909c813f20fc3468893018201b403580690046005c27c9189220642748de84bf127e086c0d88137035205a485892a50e0a4a4c9b38249013e0014963421b8422164cb0e8847024e1a3444984f900d6440c034909d00da462425f893f107e06fc0e190b1203a034410d832d1069086e27c868d0d6e41d42c7843d0f66470c10d92952495084641f868d0b26224c035806911f623a427c847f2206427449f88d70422213409391c8842323a40608023036206a4858819311b2594410846d391260314060858500da01ac0348023002e12142a586d30b261be4346874511f613e48c49103213a12fc49f88d7037e04dc91982108e8b164c242854b11261d1441381bf10c1209e4498023002e06c409b84f70b2601ac0349103213a030405982fd121a48cc10647458d1a12142a58191021601b4035806909f24624881909d097e24fc3a28363036e50142c7474580d6440c0369189237a12142a580c100d2008c3a2924d034e216cb3d884e8e8b008c00b81bf026d1be62c9848511ce25cc37c8857249a1d1237cc48511ce152c011801703621be409b46d3890a031406085850a96224c08c8023002e157447386d3036204dca6289730df30cac41489268da712142ae8857249a41ec19686c58d62463a08cc8930cde1b4c08c86c50d4a164c34c89030df2209c334907b09f60ca447348278d8a1a642c988930d3645d408c86d30d4a240c519855d12a11be636982108d8b1b4c108889302321b1428985050da619bc41386f9124a493c41548279126144c27c84ed12b2493441846f99126046436285130a0a1a841928905249e209a362c6d304220464337893509da224c4cd84fb249a210208cc9a7096e237449785930d8a14ac24b806b125e01b406289a7096e03042c28c7921f201a484680671f321b4c46e86c50b2626e433780b3041e08340c481690362411c4cb8de1007603cc08c8311279a1be41b389890dfa4d8c3d64c798da6237449789a70b26265c34f83cd13491b1606284b7018216142c989b9112601b403580690d89269e46e892f0b2624d2497c6d311ba240c449892f126a1a6c34c917512a30c7447349358da6240c47d89730d4256aa497c8dd112612dc8c788930aba1b4c46e89030d3623fc18e890e9207224c49a85930d32269a46ec6d3125e237448188930d4a25444d3c9270aba24e24a8c6a12c3d24be195890311261b4c9e086a12336239a481c6d300d601a4481832b064a235c34f831111e2254447f490380d601a446e832112061a7c188892f127225461b3860b0df51d4619689508e8b0cb441846d3a2121d4488791fb10d61b4c4468745064247523a2c98d0e8a11fc34f89a718f249ba8eac0c50182161444988710d02484c1b386fb0c0a5464a8751099126143c3694829a46647523a8d22f10d61b4c3a88829065a2112414d2330e891d4643586d3221248bc0c891fb10d61b4c340806b00d248cc188836706f6492c196881310521d4490652338182008c909837b03ee069a917c0c5221e03042c2866f0a95484e0358069062148361658355067d47ee887888d221e268443586d30cde224c035806909f21574190890f0d3e0c444d3836706f6248416583550aa6152c0c8926f247a0cfa8ecc06900ce063c9cf854aa3ab0c8448351d381b216528e7c47b098547260b78822a37b175caab493fa2ba49ac17e893e8da7443c44986d311f6239c2c9919b8aba23fa871c2fb21c51b16881909d23125044340924b0d8a0c042eb890d0d3e26928cbc3e722ed268644989a10aba155c4b3507b908a1574418490980da01ac034907b20be175c83946d3a21e19bc44980c50182161448486d3233615742ab919712cd466e06280c10b0a26848cbc9910a91463e4dc855d12e51b4e06280c10b0a224c03580670b2626e44b99179079a269434f890d0da60bf49098f608da701a403386d31e6d45e62ae95170aba0e54036806b00d2544484690f9121a0c4419a836706f61d1c364891d0dfa4a8c40992a5263a1d449dc5175920e1574487515d80d601a48a1c2fb05f2419289ac50f25ca49ba887c6991146443c435453d8aae14f2887c6a122130c8443850cd80da01a433a95232193062417650bf80d601a433a866d062d42e623d86d98db21ab2854c69f2a0d31ce2d4806d00d631ca840c2af0741266e25b895912c213bc4cd4d3f8bea)))) (q (q (ReplayFast.packedGroup 6 0x284056843302b605640b487251f8e110c7ec8fce8e4b0bcc9b5899707ae3f142e4869f076e00fc18387251f7947660ad92131f9e47640aa9209245f0fc47e6521388864762906c289051e3f0498d8fbea413060c97c43b180d64bf40388fbb006e087c01f803507623f120f2c1e502c106160c28fcca3f74784a22516baab206348b551e187da0fa41f08f091f9a47c47e242b784e60ada8ecd1fd1f8d47560409530a1a3092c40692a3000243428e4d1bd0da23f2a8dec3ed1e12466e07292b8a31f1854408d6351f91084e144881104260864b638fbea307076c22b806d0bc63f440109183248603347e580e5080a3c228c5d04b1f6d460e2f18fd10bea3ef42e482ad054e3f0c7df92c325a61cfc8f58fcb0c9a40028bcd1eb1f9545d67db8171261541660f1905902ca057c269801b1f9a0fa41f88fcb23c23c2282cd0591e1206148b5cfcd07d20f8c7e592791f8941660f183f107da3f347e584d3089a3f662cb85848fa30a6421d83d707b212dc26f84d70b923f3c7e686c303a618dc2b887af0fa10e962eb83a5088a0f3a6f9d32709d536b6257924d0281360e6c18f8d07da45ca6c1c3e107ce3e8a695c2eb24ca015c09c4caba21e0d5c1ae8caa8cb319646d683691b0528ee32c836d06d634aa26ac4d5099619e2517ca15145e28ea50aca151451322e6458df29fab3f5413c82731fb13f567ea827720b1457656b8a5aa2871a84272510f86b60d841aa8c22a093512c8204427a21e41242138fcaa21f10a42118fc8a213016409f5033822a26f27fcd14329592c361a781df0691285e4e58b0d02262b3a50aca15142d2b5eae8968b15ad3f961b8950e9ecf04140d34da19ac236841b48dd69b5336a46b583691bc53d0e33f94d69e630fb41f08f9092b73e941f99182929f0cac43748db89065ae2459c133129d22be45988db06ae22ba45bc6410fa9214e42988b692af19eca51491b8d7a1ae448d4933926613cc282896a9267255c27c895a925311942ca492386c2024408a81bc922b11ec279849c922311f4088849c90a7214c49989291246244412f808b010a022404380911ff23f9420781931235237e35d86bd122922ce1aa8361116520b6352882e904b2094416832d11bd3c3e1a9934a8043008430688a09e1b058418a498f84f209dc81949658ce219d42fc48d7807248221a6c0bd0176022404388d707220d3246bc089010e235cb5548eb8c0a0fcc8b540218042229a46bc0bd017623aa010c8d7017602f44c78089010e18141c886af0ce21a647988351017602fc2c3802902ce02f41c88021016225944408875115a21ec448888f06d256ea4c7c60510aa52cc05d80bd0c0a21540448087131e5984aaf4f0b9e1a3d0c78582731e1d3d0e13b82791e853d96338957a9e63022c043866f0a9d23ae1c782d711d53ca67988f289ea73d4c30a8f648ffb022404393ee8edb1ff43b689b090d3226c434825f10f53c367868f4104f63d9a881c3650f0943e6101852aa1d7060c18a50e38a8a47d286ec1a12ca1231ea1888c72755434636e8070a1632c4c0898ad494d3045454f46678cce29a453e492f81b624ba84ec69f0635420634786b706e20d64a41507d8c06411c1818678a0f7094c11482eaa0eb133c8fe504785521ba2816d5670a91409e7a583f121a13aee16982ea9afb35f401a473d88b63aea2ecc6090bb108d602f806100ca3cba10bc0d7050e085c01e8273056a1cf411a501d89063dd6350815b09cd39ae24193ce9c4b430c28b8e1380b212b26f0d33b1b2b11ec91b4c7988fe524a593c6270c352c8e22d8958946703e407e854a934f18a4345922893430a54125499b8cde2c8a32ccdfd1b2a0dc469c46198d72266c3e686190e361964962499b902e1f9432b86c6932f112c1ee465b8d72196a4c6c0ed0b3d262633e878492ef148c3594967803e47924b2d4a901992566156864092a309dc14382b4927f08bc91649398206059a3c6c4490f1924d61f69026867f0b3419f492f851a4a1c83e4927850e0ae2492d0dd0c2a43aa490c2fd21c5247611382a304a5244e07f8e24876711441d983de921b0b3c02b82ec920b00340098810920703dc0b1437d86fa56c49dd48e98aaa163a46ed66105d523666bc803502360bb246bc60510a921961678e6b1bf5216e099926490af51e4925484f8cee19c4272484d86ce1f6ca63484585f23dd49b28332907f1adca414835a37e12b2418c7c5102d20ae52e8367210120a62318b268ef71dec3564827abca18623bbc05b1c251d1635e835928811be60ea81a68da749cc12b46c58bd21602289c21f04a512fe0e8935684371e4c3bb409f911a086c04f811910d6224c454832110e21574276806d00d601a418890bf06ce1b2437d88150c0a1fcc2ff8249a4de225a10dc88d013e13b406280c10b0a224c0358069042226e48c7858f0f66470c364836722ba55f2108c8930b261574454409f818a03042c28119112601a4033809f031e084410d8249108241ec2c9424989f6388a10dc6b112e508460348067031e084441885131c4508460348067031e01b403584f91c46211483d883f2312440c84e902d237a55e204fc211013e25dc08c8893043613e427d89b9298a211210dc211013e25dc47f80c50182161408c889300d601a41248593107e440c84e89b904360bf41958845121e) (ReplayFast.packedGroup 6 0xe9c25c8fcd032e1dfc402835186a23efa0cbceeb1f9611347e784491f9214dc050870f0f5e065c2b781b10b1222c21d3d4630ee215ca187cfd301fe3ee40e580651f7a018c03f80a5074e17b437a80af0de24a4c3d7876f061e12dc2b88fc70bae0f3c00993148ae312dc07f8fb9039600c426f84d71f9e3f343618571272a3f2a187c0ff1f7201fc05281cb00ca3ef403185ed0dea4a4c018830f0bae0f6c7e3430f86ce01947de810101fe00bc1a88fbf11ca0bcc18749959f8e175caad45ed820203fc223844508823f3c7e38fc924320eca1d3cfd30b920e9c34f830f81fe3ee41b380651f7a0404052802f06a23efc17c830e874f040c080948486a30d2c135430f83960d9c031807f04ba0cec47283511a5a1cac96987590de218b482a406581fe3ee403f8103020202944ca82f306123f0c0e5830f1f8e019438983a71fa617b446084451f7e0cec93586f50eb64d141ca839924763f02935c8c11f7e008c01480f5019e3bac0668fcb08923f2430a8b84861f26540808103061e19e401785ef04a948362f785f70cf12656017825292cf0ce4135476d81ea12fc0a98fcf096e12f42c285991f991c4e0178254852700f4053c16f258d029605280a71fa60a4c3888fbe814f029c22784590d9f3f2c2f9d1e11f8d17b616d80ff06120d2a1d4c3eb1fa1029e1428023005200bc07a80cd014e09ac4b38fbe814f00a41428023014a00c400d897f014e19141d3c5ed0be5029e0188339014a0a1407880f50206124c083848f1f6e10847dc8fc90c8a17242fa8fc70eda161c7e740a59f7a0a547e182891f8200a40528023132902967de82891f820a547e1828527220a5c7e984551f9211647e383a908b63f3c011920d1f960a3c7df82891f820a547e180a7014a03c4018801b00520ce44bf83471f7214dc4d8870d0e261e041d38fc5243a3eec10a86cf007a4e9c784520d852e3f4c07a844f241945ae22a841a845749ac114822b09aa3f34019801d07b202e4201916aa4d700cc1ed45b185b25b042d85255852e13042eb9254a413018c10c80811dd60be494a931d1f724b4c2c582911f9e073c7db80ff241248de2018fcca4670a8496e517983064b324d0c39f053e48ea300c3012ada26820e3d29311c903d63008fcb1dd603d47de81c700ee075c0ec8f091f6e575c7e14eeb81b234fa4b7c01f00e5180669f8eeb0c02075c7db4601a2f203d47de81c7018e180406b896f1f814766117826a9dd707647e14ee981ae34fe03b8f0886ef0f747e340f583ae01dc07a42998bd20952113c16f1e1103d67db8f0902de07647e181db1f9e07547dc80c7044e094c69f82f31fa64a9422382990e0a03d43ad80d706ed089e0ec8fc303aa3ee406480c7018202ec7748eeb0452089c7df8351067627640f481ef15262de41af81bd837a463e38e86be9a7f031c12a85e51a7e3f1c7e8807707e63c223b8c7af0ee145e60eb816f1f6d41d6222844708823f1c7e790751f910dde1bb8fc081eb03d403f81c705f61d023aec06d00420334a1f828505520a7c7df8fbd1f82086493882470e5e1d748c79368a2d74794784496988b20f7a4b3c28701d63f023c7c1e302cd0606075932e81b70bec7db407781ca01ec03b8fd1031a3f3406d927908023f2a06dc3fb1f8901de06d80e500ee3ef44b391d880ef01dc7e180e512be4e9403d91e51f9a3f140b48181003e3edcaae81cf1fa60fd47e5923323bd1566221843722f23f3a161c39f0585036e8b58fc680ef01dc06d446b87fe0f641d58fc4846f133c4c040db80ce0394a6f8fbf051e4ae47dd821500f647940c08019006e3edc4ca82fd1f82091413982370e4d01de06d8fbd0bd201da06dc45108963f2c22b843300ce03940ec92871fa6036c7e093a7246d036e14b80e525723eec10a824100c63f240418fcf1f96036c32589691f8a512c93582450e4e1cbc969877d0f1e1bc41d3855908d525a67dd8215048203944b4818124d63edc122929329e54a1e156955d08b200b40665271804217442e78fc7268e3f4a935c2f301ca3ef417e8fb725f606049b652118b9218dc7e591bd819602dc238495d8196031c3618fcf0b36161231bc2a31f7e020414e8fc105563f4c03082850196031c06d843b0c961bdc377875d0e1618cc31b86150d863f247e785870a6a15147dc943d067606623e8cfd30c9610ec06d85c9050a032c25b87d11f6e01840e7824d1f7a0a8c7df94670f6218cc31b86150d863f249358fce849b073c030830100161bc496892d3001e0932005c0090016257215bc64b01b60a1415482a51f7a3efc8de8fbb2586484415b47d187a61f42935c3d318ed4976142829d053e3ef47e1821906024956126870329e920467e98445088220447e3426588820992926c4031e1148fe7db83091f85363e0808d8ea3731bf48dc82f306123edc0b78150a373471c8dc8fc70bca0fcc7e8523d85e60c24a7a8fb6a4734a2c7de523792be3f141fa8fcca46712dc14b92330da255cc7dd52338e56481417e8150a3b317a403b83d881cf019c07380cc8b2f0fb41f88fcb0b2e3f32148c08105221bc2056c1811e1202b47e691d907e23f1a8ecc15b08660f740c080ad1f9a3c249198fd3088247647e452338bc6484e2038fd0815b0604784843302b602b47e584371f8e3f669b5872587f23f12056c1811e12)) (q (ReplayFast.packedGroup 6 0xa6c7de8fc31f7e0f5c1ec84b70b920acc0aac70311c9040e011802901ea4c3207fc02901ea03fc7e081031f7a055499040db8026036a0aac0ff1f82040c7de829d00263edc0e7808100c20294017843308ae114422c80af0dea3f3c7e48fd30eb21ec430a93030d860bcc31c85c904b5040e0098fb7039e020403080a50602040c219845708b202bc7e78fd30eb24c0a081c0131f6e0c0410c80ff1f82073c0408061014a03c40188023005203d408187330eae1bc413383790c5a3f4c150930c81ff004c7db81cf0102018405280f1006203fc7dc81551f9206047de8301039a040c3ab86f106e610d421f83951f963f3c470819f23c50736219845708b2519c7e781cd1fa5060607f8fb9020e04140098fb7039e0184017920d0302032c219845708b2096ca338fcf1fa60bcc0e6c75b2605060607f8fb9020a041c906856882ab03fc7dc8107020a00c422881551f7a48341ec415588a203fc7dc80131f6e073c0408061014a03c4018830102061d5c378837929da4c747e7872b0ad648141594103a5624b4c0a9934f11c903fe0098fb7039e03c408181990a6a055407880131f6e073c0818199014a020429a815701fe3ef418085651f9e0864018818107be12dc96894f508224b820c0c5c904ca460c7e9415788ae11447e785371f9103fe04080a500263edc0e780610322055c057920528ce1ec4018802f01fe3f4c0c085c90bd2485c7e88fc90c921854319418180263edc0e780a501e200c41ef84b705f64b4207fc2ab0bea03fa0abc013006200bc2198157126217d416d8dcf07bd055e7e9844102ab485c7e4410380263edc0e7808100c20294386870f256202bc0328fbd02060aac40841038866004c7db8031004600a401780f5019a03fc2fa8fd30876511207fc25b07be0bcc25b94f480cb1c34969821900c70c041224013814a03c401880ff1f7201fc032818100263f4c15082ad054e0aac7e08fc31f7e3ef4774833b00c6040c0aa8fc70ae23f3c8b58fc9136210fc950415580ca004c7e982ab1f7a0ab47e182a71f7e4e0403280131fa60aac7de806301fe3ee41568fc3054e3efc19d82a11f823ba40c080cb00fe029407880310e4e4b4c385877f0de1040e03280131fa60aac7de82a71f7e08641508fc11dd20ab47e180cb01fe3ee40818101014a17242f58fc711621cb4123401380ca004c7e0829f05360a747e18fbf1f7a055439381570b920be4472415782aa1c9c03280131f820a747de829f1f860a6c7df81571f8e0be43ff415780ca032c2b4415581fe3ee403280131f820a7c7e1829b1f7e0cec14e8fbd0432060406580a501e200c4398870b04ce066430a8770802701940658103020200c401780131f7a05547e3920d07be057412b415581e203fc7dc806500263ef41548fc305463efc19d81811dd201fc05281551e12017c22280af0e1e066429a875907320dd449786c31f96478c7e7415580ca02dc00d91e480273ba40c08065019603fc7dc807f014a00c40aa8fcf088e004c78481571f8e4dc477491d51f7e0a94aad8fc282af3ba42eb950123923eea009c18100c603fc7dc807f014a1bc43b786f5252603d40ab8fc70bae53ec4068013000a0bcc1e79285096e05a40b2415780ca032c0818101006203d40ab880926de3f4426b8197880e3f320abc03102ae0f5a0aac03102aa10ec2228fcb0c8a3f1a0aac0631dd2060403280ff1f7201fc0818101014a00c437a929302aa3f0c0c080ff1f7201fc03280cb00624d844ca4155819602dc1528fbf043253ec0aa8fc68303019406580b701fe3ee408181010062008c01480ab039a072c7e78fc323f201dc7e98f0902aa3f1c1f6859723d23f2a0aac0f50eba137c7e885df07bd019607f8fb9006205541d38fc700ca07349b08fce80cb00a401180f502aa0334a2283511fa606047e0843b019e065c7e180651f7a03fc7dc807f0bda084a322c4df23bd17b61d38fc702aa00c49b843a78052008c07a815523f603321a8c64102ab0d440aa8fbf01fe3ee408183a71f8e115c22884591f9e15447e48fd30a6e18545e843a7830a0d440aa8fbf086602e40cb8fc300ca3ef407f8fb9014a00a42259343089a3f1c7e98fcf0bae07348ea4351832e3f0c07a8eeb1f96112c7e380771e12035c7e0839f22f248ba0aac0ff1f7205540e68fcf08ae11343674185a3c23f2a0aac01b02aa11442248fc71f9602e41f683e91e120614039415581fe3ee403f80a5086601947de8063015e1c3c05c81971f8603c400d802f1f9209ac19c89b11f9e115c2268fc71f960fb4784905902aa01ca0cbc0ff1f720404078802f06ce065c1d3870f06a2116c22a85ed1f9d0d461d3870f032e0c3c07f8fb906ce01947de8103020200bc32285c90bd63f1c1a888b1839602940788031067647543bfc199087a1dc629a84211f91191632281968bdb3f244d8833b06a115c626f8968874f065c18780ff1f72072c0328fbd00c601fc0818101014a00c405783a71f9e15c421b84351f8e3f2426f85eb076515c60cb80ff1f72072c03f80a500ca3ef4031830f015e00a401180f5086615bea2280cc874f110c7e385eb27190c3e011802901ea033c77580cd089e3f2a0cbc0ff1f72072c1b380651f7a04040788023005200bc07a8fd3061e033c77580cd1f96112c22684491f8e3f3c7e486c30a6e) (q (ReplayFast.packedGroup 6 0x1840058fcf00263edc078809d1dd63ba47e58fc102e20a8414d81531fa63efc37f877d01b501860508fc700263edc25e8fcd096e002c7e7802300520184074d243030901860658980801b01dc784806100263edc00682a91f86073c0328fb9020e04140508fc724221a741f980e881b701947dc80a11f8e14d42a288051f91018600682a31f7e0204052829d1f823ba40098fb700c20aa47e181cf0dee1e041558fd30196002c7e780651f7202847e380ff096e12f47e6859901b647d47e48535100903fe006829d1f823ba40098fb705523f0c0e782a31f7e020405280f1005e4b441798256801b00340328fb9020e02847e380310036008c014802f04a6095468885e1075103a633c85e11fa1036e22990e2801b002c7e780230052490c7e5400b805e002c7de800d0552036c179825281b7002c7de800d0552004c7db81d101423f1c26080651f72029407880db25a202047df80e7868e230206dc02f01cd00360058fbd005e3f0c06d800d1dd23f0414e80e78212172412a400d9f8602847e380f100263edc06d84bf0e0e1dd4958800b1f7a074426080651f72041403080a5005e4b44148800d1f7e0f3c15185c901fe096c7e993e10d8625e2005c0e901ce3f040508fc7032a3f4c2eb815500263edc0e884c1014a03c4084800b25a105560508fc700263edc078829b053e3efc7e1830102aa12fa0cac0e71f82004c7db81d101423f1c26080651f72029407880f505420c3c07f92af25a205a417983011f860e7c0758389033a081a07fc0651f7200c4017808101063efc07f8fc881cf039c69f414f8bae02ba073cee901cd03fe22a826b034a1082073c0131f6e02940e8928a815f1dcc48283ce80cb019407f8fd3015e3ef40098fb70392029401480f505420c3c0a780e725163c220a7c0ff1fa602847e3844f030901960098fb7015e3ef417e8fc100ca02847e38023005203d410981951f81019677480ff1fa602bc7de8013032224dc7db81c901423f1c05280f101ea032c15682a71f863efc180833b00ca09940cc8443086e14d47e78fcb0b0e4b6c24792d681ff02bc7de80131f6e07240508fc7014a175c222819f044e3f04774814f060203fc7e14227833e032c0508fc7015e3ef42eb80131f6e072407880f505360a7c7df8fc30432497419d830124aa12dc25e87ff029e3f3c7e687271dd61c2c7e5857f0331067e0508fc7015e3ef42eb80131f6e067c17e8108833f004c7db80af1f7a0bf40a7c0a11f8e11140098fb70392029403f80af1f7a175c406410981423f1c0098fb701e2008c01480f5019e3bac0668fcb089a11247e792071f9102be01780af02123ba48158fc082130644057810900263edc0a782a305523efc7e182fb04c9053e0578712821302847e38013004600a401780f5086611142218fd31f9e0aac12d80cd05b60424249848f133902be0c880a11f8e004c0118029005e03d40a782a9015e3f0412982f305b60424249848f032a10cc22180cd133a3f3a0cac0131f6e072403f80a50d9a34fa057c02f25d201fc0098fb7039202940a782a9032a01840508fc7033e3f2c21b80af240a03c407a82f3247a1d0425f84bd02d23f3c7e6839f01d61664107419f829e0aa41cf9388832b17240508fc700263edc0788023005200bc07a80cf1dd63ba40668fcb1f82113422492e91f9e3f241799206829f004c0c88937005e053c7748fc125d20b6c18a414f80263edc2e48fc3029e3f442f28fd301b601840508fc7088a0724052807f0dea1d6c07892d1096e067c01782651f7e259c0508fc700263edc03f81c901e2029496884bd1f9a13047e7874102d2018437a875b0dde1c2c1b98227032909960508fc700263edc03f81c901e2029496884bd1f9a13047e7874102d2018437a875b0dde1c2c9bd9345044f06c41ca933c833f072415186371f7e3f2c4ae9054829f3f0c0c880a11f8e004c011802901ea18140a782ab033e084e21984370add067e00980a1032218140a782ab061e3edc0e4807f1f8e018405280f1015e481406d84bf1f9e116c3b6414f926e25942fc8673021105362258fca81d3004c17e8fb6814303a40098fb70142040a07fc29f054a3f047df8ee923a90286050814f01d20bcc0098fb700c200bc2fa85e925d224741298fd31fa23f047df82a90c923ba47e181cf01fe519c1b486d5124d028669f80131f6e05bc05080ab0866053c2e480131f6e0294078803107ae12dc0a692051e363ef42fa85e91fa63f4483a819682e3004c7db8023005203d40b8414f8062053c1ec4171a65203bc7e1930f06023ef20a7c0e905e6004c7db802f0196096c081c2fd1f7903a607484571f9e004c7db843303a2112c7e58eeb01e202942288fc901061d040b480b9003601cc11340e98036067c7e5810301d23c22081c1031f8200c41eb848f096e0f640098fb701e2053c2678fcf03a2054c902816f1dd217240098fb7014a3c6c7de920d0bea04147e98fb9088e3c0a0a7c1031f823ba401883d90b920f5c247920b002602947e684e502e2053c9028f1b1f7a17a4909419f80ee3c2401883d7033e07367e784cf246d067e775803107b217241eb848f096e004c7db80a501e2074421c92d100fe002c7dc8fbd020a48320c0c6c51fa1053e0098fb701e212dc2678171029d040e0098fb701e200c4081829d053e) (ReplayFast.packedGroup 6 0x1c7e380771e12135c91b400d813a3f2c03b8f090e4a02847df8089013a3f2c00680071f8e01b400980611f7a0a2403b8f091dd2017c07a83ab015a1bc40418fc908a250fc0668fc3054e02bc3e891fc815f001c7e380831f9211442c040ad81423efc044809d1f96001c7e3806d002603d405683d9287e03341eb8fc3054e1f42056d2d300ee3c2402f80131dd200340308fbd0512001c7e384511f92020c377870b08ae3f3ca2f873b013a3f2c22c8fd30c960ae41ca80cb01423efc07a80ad1f860e449e382f306720d1c1228fb9001e055c0cc40ad802601847de82891dd201dc784805f000e3f1c2288fc908ae3f3ca2f873b013a3f2c22c8fd30c964002050c09d1f9600340038fc7002601847de828900ee3c24774805f01ea020410c91d528ce172439a87b107f23f141d593fd271a0f647e48fd301961854325892f04ce18d41ca836b26a23f0a04ec00728a63f1a006c811015a3f3c00980611f7a0a2477480771e12027405080db1f86001c7e3806d001a47e2056c01300c23ef41448ee900ee3c2404e80a101b63f0c0038fc700da03d421c8447087e3f2c7e98fc9055a4aca050c43301423f3c21c93411f95028683a8fd3000e3f1c0098ee9099e460ca2a409d800e3f1c03b8f09001603d4050809d02c102860038fc700ee3c2400580f5015a059c04ec4d709be3f347e78439088e3f2c7e984070141001e00580f5000e02ac04e80af096e05840568166800f01dc784800b01ea0fc47e6800705e6041c00380610205001e08491e11f9601dc784801300c23ef414483f301423f4c1f38fc5000e03c4792814c81e305a400580f5096e051c078400780c23ef48f08fcb020a01dc78480130512092c95186dd0e5e1dd40848ee907e23f3400580f500e2001c1e784b7029e3edc0e88fcf089a26020a7c18302c104260308fbd23c23f2c0828013051201dc7848ee9001603d404e80af096e059c0b082f302d24342082c5d7021102be0578443020a3f3a057d1e11f96004c0308fbd05123ba4057814f021317440508fd2820b47840848fca813b004c0308fbd00ee0272078c1611f6d018603b8f09020a3f2c0aa81051f96018406580771e1203c4362872481e304140788fca829b1e347e44105a736018603081051f8d01860308fcb00d603d422580cd005a00847e885e92729042622680771e12165c23a410580c23f2c03b8f0907e204147e641079f6e060c0af41058b3a11b2030c06101e301dc0838f0880c317cc0098ee900ee3c2402f800b01ea17a491580ff1f763f3c01e843900c23f4c115828d04b6100c17981091f9a4ff47e480830d9a053494240618bd203d422c8060802701dc7848fc100263f440a981851f9603c47de829d0bd20412078c1851f963f040a9806d00ee3c2407a81951f7e065c0788fc901160334150829f1fa63f0c21d920881e306547df8fc101e2065c0c28fcb02a601b40098fd100ee3c2407a843524123f0c14f80cd1132178c7e986151135065e0c28fcb1f8201dc78480cb086648241618fc2832b05c47e041859f8226b40a9c15308e21b3a0b8c29b057d054e06582be829b05a40a98fb681e351c47de85c927060afc7e980cb0bae3f1c2c08fc500ca26b47e5406580ee0fe4784406180da033401683d8802701dc78480f5004201842e480651f7a01ac078814d1f8e17347e980130309053614e80771e1204140a6406580c2008407a85cf0ba23f4c7e382a10a8d018603080771e1201b4032406182e23f4c010860500ee03d40ce81951f7a17f40cb9317019a3efc030829f01024b0c7e192d300ee3c241ff84071f8a3f342c890750b163f3a0cac0771e12019403b8f09053a008407a8194833f49cc12a419d80ee3c240cb806500ee11ac7844197804201dc78480f501960fcc7e381958fd606162028fca82e3008403b8f0901ea004c1508fcb019a11640aac3ed1f8d054e26b8160821307440e9923e820b0414083c4051fa10416115829881ff50bc91b40f181ea4c82074c0b9016e18fa06dcfb7039e45d2052cfbf28ba3ee2050cfd108be51140508fcd00ee3c241fe83f11f8a3f1c1d5955c8143113c9a0409da3163c22030cf0900ca3c247748fc1053a3ef41508fd30b9e0a6c7df92c30e561ebc3ac829f1f8602740308183032d018600580f502c2057c25b84df05e63f3c36193030ae61ca419c853500c102767db8ee91f820a747de82a11fa6173c14f8fc31dd63f2c04e816f0c0212dc1ff95611f8901961f98fc680c349dc7dc401381de48ca006c00b00560064016808b00423f247e8843d1f8e178c989400b81423f1c0328fb90016110c21e84371f9e3f247e5854523c5002e0508fc700163f3c0068023005203a2006c061001a3ef40508fc700263edc05280db01e203fc7e985d7049a3f0c14f82a51f823efc15b92c31f961cbc3ba9463074a3f2420c8fc481e3032c030800d1f7a002c7e780a11f8e004c7db80f1013a3bac7748fcb1f8205c4150829b02a63f4c7df87050bae071a07fc061001a3ef40098fb7014a03c415682a71f863efc0e783012649036e030800d1f7a002c7e780651f72004c7db80a501e215147e4808301b603fc7e982ad1f86073c98440ff81b601947dc800b1f9e15147e4853500c200347de80a11f8e004c7db80a50bae093420a8fc30c2a0a947df40db8196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c9e18525179a2f5c2ae8bbe8bbf1a1c3418e86874b13b43bd83bf0965047608e812b006903b607683a486eb0d8c1ba43478d160d1a2edc2892875175e346968484c70fac79840d381a625420e5c1cb04c5089e0338226846f115c11b414f83ae053a2e8c51b203915963528564838f06fc0e345cf890638920d7c1dd035d17360168ff48b2f487c66645918d0a181a134c2dd04d1162e2458e9485b70b6c6dc457f8cf654922b9c68d146915c61a98e3e8adf209442145658d0630f219dc33b184115661908c168a8f16ac86c454587560ed4259453f80ae1d7a29cc29d28ad14de09b813b00b24ffa271c44908e10a9e15393b68127034c3738092898319bcabb407780ee360c1f883e907c63e2a03bc07709820ff41fa8f94898345942018f8680ef01dc8b344bf8a46167a247c66d0cea0692235c6bd1e1d11460968060888b49140bb443f8aba543a21ec6990f8510de1b89602886b18a419e443389a60c421ddc5a92a1217e415583ba8463093c118442b8cfa4f22212c523095d10662919263082b24e49b984ae8823246435643cf8326197a1ddc45b0c810ec61cc86d687531b1c913865281e319f407843a786ca201a1d2c44f000d0e2691a84c680ef01dc8c043798c1e21521bbc98d08e2167a1bac115036d0dce600964316b10da61b48edb0c563b821b4c6270c523b5a121c8cb1189074676f8ee70c4a3b920a8c07d00be0344a8f401181a200e403886dd0dfa1dac03e805f03a2110caa584c1250a00440a88243079d0d4646c812924c90d1e2d1862b0bb50a0e1b280910e6e0a0a19ec7cb0c9d0cee27e8a4e811b02347ea8fd6861f16a4b5c430b89ce03dc27042c380b212ac90f813c80cb0b5c1bd80652ca10ae618a83170552067a15bcb1d05d50ace29186b485470b3c29c429b86f60b5c9eb410982b649ec0848d5f1cd90a665418e9b0a3639d2148c25f27710a1e27b8555255909ce1398ab106a62aba139c35d06ae2baa133c36506be30e2132c06d1b81078633e93f6835b069c0d681e10a9109367c584251f11092ea57907e811b02347ea905704f641a2021c039008601147a24247876e0f5a122c01d005e04e2115c0b72cdd037e50b80df0222045450640df94a6043c671409981be0262113c0e529bd088602b80530389086602f82892509084e12f8a0883a7112c27141cfa05a4ce20e6c0f90351071e07c95b4834b0edc1ed419d9daa149c53e419999b634d20cbca77106d065623384611c5106161b491bb0db60e720c0cd0b1da905de28293be82af137c9d64155a746171a0a9c3bb083d05362e3867505dd052e486938a828f198432e93c88213015c026818e820f0b3c42f41058cf6521a081c2cf074251cc18940ff8e22427207ac463291103c608893c881cf00c400f813681b7036c088811315a5036e588810f19cd033e067827704f2431421490c6819f033c13d910b08524432067d0bb085242f2001c003200e3fb41398ffe815f02bc81481751e6502be0b6816f1e4502b62aa8ea0815739fc2ae8ea4814b3aa43608ebe81470b5c73c40a18cde19dc18a409d879a1772041c0c704a901de6c183f91f2d019634d885524c65a0c18a83a111a635bc4894063881e10ac63c40618a364f6a01ec25f059a0dc41ab833c80270d5c657400f8642343a006c1e70b09002e711817302f205da004c43903a61bb2003c2ad254d001650a8a2f06da0dc451540038006444413c90ca800709ec13b90c08003001ca2280771e1203ac7e0815500020a2c7e182871f7e0a347e982891f7a02a40068fb7000e033c05c80b100ee3c2400585f5238e0c0c185853f02de12dc1d891b90db900060068fb7000e033c03b8f09000202aca2292390ab23f1c03b8f09087210ec7e78fd30bea03fa000c00d1f6e01dc784816f002600240008fbd000a00347db8007019e01dc784805f250a000c01e87411f760bcc04e4005810201fc7df80e71f71000603b8f09001a3edc0b78009001e000403086dc8003001c06780771e1201c400980010009018695186fd001a3edc003800b03f64e149b180a4801f002400780050027001c0068fb7288a07447e780771e120fe47e291e108063f1c2c88fcc800b004c7e0800d1f6e001c06780b900ee3c2402f86f1250a34649698005096e091c1e685c906ed003e0068fb7000e033c03b8f09010201fc0518fbf1f7250ac94d4009800e033c03b8f0900be00347db8fc3039e002437892d3256202e40328fc500c23ef4180880d00c602842e4800f07da0acc7e384b726a5018603080771e12020c01e8fbb013b087c00380b704a5020e0068fb71f86073c03b8f0900be001c06787010013001c059800b0102020c7df8fc900123eec110877700ca3f12004cfc300ee3c240068fb702de01dc7848009001a3edc0e78007019e0bec0564061800e01847de80651f8a511403b8f09000e02e48fd809c815b052c94c92fc80cb001c032944481435114003409d9f8e10140c04061801a0904188400d80c202747e384d7001902768fd800680c3002c07a814f001b001ca22800d1f99004e0758006801b01dc926400780ee3c2400580f5000e3f1c04e8fcb001a018422b8fcf03a23edc009814f246d0186009809d1f96001c7e380771fb23c22009c00d013a3f2c0038fc700ee3c240098fb703a20732009c09d1f96) (ReplayFast.packedGroup 6 0x130420b87710c5e027c08c84e68c5f019c03480c311f61d44411887d103601ac188836705e601b43af81f911ce214427e8c4d11fe59ec478954f0c1649bc7cb908b0fc21bec3fd86310c5e15b43b286cd07391dc6061887d0656228a3b7c7910f36470c3b2924b073a15b4825441780d201ac061943306220d9c43e8c4d2cf60b5c18b86a102321dc4194832b108226e44d289730a4a25843b784170f22470cac789b4882f11ec20b477189da23fc47d88f10c161f843158b588edf04540fc8860818701ac03480c3098242fcb588c4c818721c406180c1072221f40628c73113a190c454836d00d6225c31494bd12111db629188c9013d1dae49090728ebf01ac6fb8c4c8ebb1894327475b89e64cea3acc48523811d5e55d836318111d063438689120d19363a0924705aa19dc326812d05e212cc02d8e550069098e1318fa7232e46120d1c6750ce219dc2ff81a312c91d060969265249252ca16ec2a505b91cee9238677025a1cec25942638fda098c7cd473b825a0bc402d924910f6491c16a864d078a21dc01a464d85a6491a072c0e5031a4e9425a45438a865712323c6470c9a451a361c57f190d111e361915e88833b442848e64887710ec223844123251cde02780e523c91cd604391cb09220732399c1930f591cc605d87fd071d186631386188e5f0c94596472da3622fc2395c6a109ce548c33b82c0833b1a1c0ce4729a37e12ca160c2c11af91c9e25e84bb22751c965b48b91064a2f22389c62517dd1c3e34f8493859e0c52248c6790926124401a470d95222a9c1928a94849752bc1258fdf08524242385cbf116860ac45ce470783b6167a254c4a923ed1c1634d94c48e071c0c1ad836315f11c0e65d835f158d1c061ac835515a91bfe28a84fd14c905b60b7816d1e391bf681281751e550d160ef83451ecd1bde85e8fe904ee431a37ad17f223618548b8462d8c5a4132378c355155d1bbe24584e4819f037c00086db019e1b9c71d46ed81b6273408a8a0e8dcf40dc81d864b20711b6e4c780008daf448c80d8277228119268d1864922791b561c5897f10790da6077847483a30da40e846cf8ce219d42fd46c589e2488410d84088d271ecc2c6465f848e180a329c5070e2d191623286548c73120c030851b0ba2047431bc3ab095918d656b915d162a043c67546338c4e5222316cdf52a45185e1288ce48c27028415484c083975a0456041b38366072a303d21f221117f62fe90b10222043c67445fd94b2273c08a8a108beb26243da84610a0616522f9c67d0cfe32f22f6c67d0cfe2d3a2f2cb9b13d60ca45ad45df971a13261958b4c8797046448543a58ce2139a16ec6710cee476214cd4f906aa0d8c57942298a1e3282080c1010f1d018e5768063159906b6a4694aa830306b42a7406395da0d64657400f8cea19c41e584ed0a4a146c8fe83d707b6115c9e1806305a608a416c82dd10ba181414c83a5113e06040078d6d1afe130c3ec94d8801f149428d806305a60b6416e822905320e9400784ed0a4a146c8fe83d708ae4f0c03182d305b20b7433a867107b608a442e860505320e940c0889f079653643f7879d09860c8467d44c388fe159c26143a58cea19c41ed885d0c0a47f41eb84572786477c27683cb074a067435687ef238613246b18d671ad6350c2ab8cc489934f0c26485df06e2368c6d28557198a366a2efd24b0fae1b1c0528627263d13261908cf8874b1a1c1d286ad032a1fbc3fc91c30f3a1eec2f285df0aba1b24264830121fd17966bb8d450aba5b122efc3211a090e96343847f0aaa1ab43ec84c28533146c8fe83d708ae018c16e82d323be149c14c93c317aa36ac1d28e1f1c8a33646ce84670cfe0d5414343a5874a15545e443a5998a2fb214cc5270a4a2f7a0cec6890d0635aa0c0cd65064233ba031c5df0a4a146c293806d07ae02fc08e816900c6067434384ed030219ec22b80cb0c7a0b1c1e5829904da17f214cc5df0a4a146c293806d07ae02fc08e816900c6067434384ed03020b1c1e583a50cee0f2c71b82991da50e9623f86870cf61aec2b384c30f3e1e8c3d387e71032547430996e2833b13b40c086770796067474886831c323a3414cc60d08c60e920cec3d7017e19dc036819d0d121a0c6b58d5f078e12ca0cec3d708ae477c8fe84ed0cee0f2c0ce855709660efc2fa8ea0833b48946628e1c830306042f98e8a83030f2c343847f03023b3c2b384c30f461fe4b028eca830311fc343855509861e843db88e880c713b424b83cb00c60a647668ee508fe155434684c30f421edc9f94063a3fa0f5c22b93c323be13b41e585ed00c606040ce868d0bca38d2031d1fd23be0f5c22b85ed08fe13b41e5855500c6179426187a10f6e1a4a031c6770d1a12cc1df80631c9117b69e185ed1d1d18064d986951b1917f623f86bb0aaa130c3cf87a70fce46dc3098617225517ce74e86830aae489474c45ed950e3a8c70f8d0b2645179623f970118f1018e2aa846100c5177e28d83d723fa115c29285df27862f322efc5250a36149c8fe83d708ae4f0c2f285ed23fa0f5c22b93c30c7a477c2ef8eb91d7a119c31391a68bbf47f41eb84572786032c31e91df0bbe17ca2fac60d08ce1dea2f9d3c3032a464c8d385f30c2a09b489045f3a44a3ada2f6ce871d823ab434392251d7d179628d83d723fa)) (q (ReplayFast.packedGroup 6 0xe82316c5ab0c5921c605c80c90419005ea7f801690d70d6c661486186c6045421545378a6e4fc242fc32b19e120261958d1484e709cc404835906ca308a428c9130621211e68a832d14fd210eab48453106d20d641a836106aa2cba420ca69176520de242818101f2153a41acb4906ae2caa07fc2d706f65944a11960101fd209600a93789047121433c481f84221db240ec6b70aba255a40dc1590621206633b830709d50e9600f83a4902313f428a89e08fcf04d43f3480d8d3e217474484870c6d20261af8272900b1a7c18385ef0cf11ffe70984ae89bf1a7c189831109be3d923fdc53f09651fb635b96368e5734ac122815d0e551fae2ba96728fcf048c01a40f188f603c23ecc2db1c051f5e2ae87a48fa311dc33c47cb891a1dd23e1c0f902711ede28b93928ddf15d437747b3851a480a3d8c12d299508be11782708637580418d47af89061dd23d6ca330a6d1e9e09693d88f4704b4932478f816e479a3c6c1d702c91e069f884af09121dfa211c24b02de008e011952b084610a478a477f9cfa07123becfad02de427a3bbc1331c09197e33986770cbd1ca612282ee802f005c394472b802e1caa39ac0170e69124600b84908583005c1604543802e150a326c0170c9918e600b86388a7f005c29f4539802e14e208ec01702391b5600b86d48213005c08440ed802e03b21a8c01706a1055600b81548b5f005c2d74775802e25323b9c01725651dc600b8776800f005c003476d802e34423b2c01727451d7e00b883486fb005c1be4753802e236239ec0170e791d4600b8dc883d3005c0f4458b802e162a3a0c0171279176e00b8d888547005c15145cd802e340a2c9c0171af111de00b8d5e882f005c98b43a5802e173219fc0172609093600b91da8493005c8ee40cd802e033201ac0170069084600b91be83ab0b3c123413d8a1a03c2062c19312221d4c19f40c38136532402884b28183146c9f840b38d76475a04fc1d5037e081a036d25b0bb501aeb02860d1611019e07b8160804b363c0b04023849a3c4200bc249004a019c00b82f1056e148c20b4017802e092434d80670ea2542a00bc2490d5e1ac400b806704921d440118523027a030c0ff859d103a16fc3ba40678492019c01282eb0b26154c3b882b705e2030405981891f5614b408c820880cf09242c985530eca027a012c249004a019ca4f888c80cf009403382490b82066c464888c804b0924012806b0d6a1ac4337873a80d701ac012806704920304059852300da11dc92b406d804a092429185930aa601ac03380c1016601b409982ed259226440e293c31e7501b606080b3041101ae01284b700ce030c1248023002e027c3b686b10cde07fc09b84ae804b0844012824900d317043574025804a019c0618023002e19c417681ff0271019e124875124be027c124875124be441c3a089070ebe25b444980c5016601a44b8847508ce182403382fd074a170c84c406780da01ac033910121ea1dcc7ae477b87ce43ba3afcc7304911d063a882118422092239dc5c3095917662d185d88db314ac0c7462f8cba199436c43cb88f610aa124d5212a5e09241e588a30186080c39d43cb8492030c0118017114607fc3a88137103e145419383a110e20d9c85488a9112e580c44e43a580da01a4033954318361d7c844424984920e94451862f07961cee3a0926510e20c9c40f462f91460e94124806900ce18bc298877c8c5f019c034818f09da030c0fb867b1126027c39d86bd108e0d64b1d8882874b228c12483a5079618bc3a0c81f065a21aa317c3cb018202cc23bc13304110e9612480c10166027c099812d0411092603680671146092408583a50c5e105c449852b00ee08741df85c30c0a221cad98793013e4e2c3f88740882f030c011801703fe52721d2c2490186008c00b83a503fe1d4409c43a58492105c036806900ce11dc03b821d0b860bac33b83a488ef47bc12444178186008c00b813f03ee04f2124c77f00ce01a43bd818f0a5613b444988a300d6105c188824911520d9c2a986830f49105e0338069031e13b4438832110d60bb486687710aa611dc89a8605082d11de2a984770d061a24487477f8ef601a403385330ef91dee3a8806900ce1dec3bec00b103d1dee3a880c303fe1dec40e95270ee91dee061806d00d20bb433b8671040637cc297477580da019c78f904320820f9c791477387ce170c87743cb8a360f2c4a247418e821ab23b8c06d00d254e23b7c68f06e21e92012c017004a08fa3b2d25f0492542a3afc3f91e5d1d4610180c28df715d4a7046cd826612d2318c6bb100d139e1b69414882f551444b43cb825a0f2a124c06d00d601a426093e4823304cc70540c390fa105c124811901860304059806b00d2130485f8de7189a495c273852f0266081a273c119049231340c4925684930464061887d00d601a427384c1217e379c8548c4d049218c4197881e8c6301b40348067108225cc4d284ff079a3e5c0b7908a8493495c08595070d0201a4035831106ce42a426090bf1bce01b40339269249209244308973134a26e44b0835f079a11ec2788f9721ee422c3b7849c849301a403584c1217e379c124862f8a1213f44aa424980d201ac26090bf1bce223408590a9110e24543cc87f90491139e43e841791f2030c4514119818601b403580692866) (q (ReplayFast.packedGroup 6 0x3c306878b101746c45cd478b8f1607fc3c580150c1a003c5a08b7317d62e1ca5c8bf287273aac1c9478b8c1a1e2c402c00f16e60c9c3fdc20313d51e2e306878b0fd72a941b28b408f1718340c08bdd0eff17d45d447578d7a1ae46d74751877e18821eac75707aa0d9456947438cca126a3a0c36506be2cc236cc36506c22b0a353c35906ae2a322d7c5af0bf5185e07d81388c171af435c8d9689bf19d415c4455878a228a1eac2e106c21d5a1ddce2f0b5a1d421a8c2d71ae90c1e9d096350fd5081e602835706ca32c400a8ace83d30d841aa83631852005455b41818d6e1ae4771405386c20d543ab80151859003e029800f03020c1c01081e9059e081a0f4c181001e0c1c1a887a30a4a16a430281e9101a171497b84b4860f008424185170b9e014c25685a9078a1db20c0c053060e003c35283d50c0a16a434f802127160a8c2978181113a167c22b83ba87ab1a7c18382cf001e0084302938b047608f491882ed0ea60ed43ea950907760aac320889d0312167a1c3d40726221b1a183c30706a32a2c19688ee860f003c545820318dd003e007805285cf171c33984ac816b031c05a82be84431ae45f740558d0a3222029c60d0c162f92007c02100a60154167800f040f07a411d823d042248c2007c0530d3e16a402a86050d4a003c9c5823d00420b3c11d84910a624b64918889f0302181493291f707a2087202ac00f00a61a9429885a90d3e0084302805503d249ec42e824f25ee228c25a41e98b521a7c01086050c420f1c1e28a37103d015600780530b521a7c302805525b2385c93d92f310ba09440c080b901920afc0b08a8b0d4a0cac3888531001607a418a8367040e20d41b0942313e5081e33d86a71c1a202c4f0855d13c907a63528303074220ba02ac00f00a626143528531113e18143108079043a181431085a9243e1a7c2cb807907561d0442e83c90c7a032c05c80c90e22015415f81611c9a002c5998a0113fa1194324405380a616a4010819585464e2a029c69f032a385c93d80530906171401087fa80a7003c0ca92d9113e1a94302853300a608720abc4dd062d014e0ca8157106a014a0abc5a90d3e0b5c00a87bf243a0e1c9188e2f2381014e1ea819524f6106c00792d90d4a14cc47a8e1725e62a2c34f867b004236cc403874302ae014c23c867709ba0c1c18b800b1c36093c757823f10c208844de4053a5e608cc2d4876d2462014c163877f05ce3abc196903282af19ec979848b0a92055c2a9800b294627920cac5a9004218143108195078a236c16c88a2832b003c302862100f2227c3528533043a0f542d48605001e188434f86a511ea34241df819512b217ec1288711060648c4717847903763abca3b88352c6207a20cac6050c4216a41e983c900aa58d41ea800f0d3e165c35288f50a6637b468480790cf600843df88351b6609c418381951876137c32094351d561524150877f0742081a183c4dd0141065612883d5100a450c00591ff0aa615ec06680eb1c9a528c4fe400f8d3e1a9401086050c2e1714007818101724ae40ca82cf047608f41a88e69076e08441c2852b07c907560be870e832b185c302800f030202e495c80cb057e4edc06485c5113e16a434f8e1724f6217412792f7047e065425984b52d6a13b40dd81e9106a446423c81d506ce19ec40387a108f20e8405081430d4e131c68b41d58cf6201c3d086a703aa2f2c5eb878b17c107563fa860d0d822f720cac6170c0a003c0c080b925721a7c2d4927b10ba4bdc06582bf276e1a942958195070a063c18483a110390656183818e83031a7c3a0927b03aa22a2007c6170b8a16a434f86a5004218140ad82a31a1249ec0078181019603241ea93b70faa54241dd862308aa37a4b228819275e11e40dd81e9106a4f5c1b3819483d3508c412419595161a9c33d81950f0a07dc40988b10d8e2184554400f91b617440079392830316a430281811876256467241818c2e00842d482a30c0a094432087d5030213b4084418180420a8c93d841b1a12060426a81088303008433b82d7060620d46d981e90301185e44f86a50c0a188430b80b9274a22dc36c83c5075614ac10e46d980421814310869f116e16a442e824f1146185c05c93a501964e2c36c48a38b520f1c40f46d980421a9436c8ed90d4a14ac1c28711031e0c24451881d869220d440e46d9860e11dc1e380590db122de30286210c2e02e406480cb27160efc34f86a502b60f543ea95090ba20eec31184550e2237a4b228819275e11e40dd93d706ce22dc9c78015041922de33d9423106a51dc3c2881311631a9c3638bbc8c2f1814310869f0c2e1d041d588a98faa542412886408c2f18149c586210d3e185c1d783ab07764f9a3a0c5a90d3e21741eb8251116d185e20d86050c4216a40108d090c2e0f2423b87408c2f22a44ac86170c8122a6302862100b2013c2d48d0902b61a7c3ea85fb04a222a426a818e9153008433b82d7060620d46d9818f03d213b40c0c1811146065633d86a50f0a1ed46438c5128824fcc0ca48a38742080415f44418a1e110244fc60508de2276225844f0fa9224eb0a8892912f04545504893940e0cbc65e481d8d4a321c628881d1a2d22360ae82b890370e0c40d48878d423a9a3c7c78f04a9220e12685ab054521f68cd818e86a308ec1a84877a8de) (ReplayFast.packedGroup 6 0x2967468ed30ace0292056c6c1015a029232ac0cb259510be2178654918b2c8c83e48a985d60bb402b91ec8bdf17bc18b48578c9a39d468d842a906720cc28184f11d1520cea358e6283c3346c5928e751506044447c892703c20f04720480da41e11ba405c93105e11d1623387448ddf1a8428f815b0ddd051e35c81468f631d9423b94e48e1b145427e88328cb73b7464484131c7914161e3813127d511462428971075a153a222c6850d0e37720a3c147277d065e34384f9277d0306060819716e1090e1cc8650832f065c060803d0a0a090c22280c11bb5065e0cb81f9103d11160cb86b90182207c01e86a503f214144c388f1033a4efc27e8724848715fc406419781821a940cb8cd508a2065c06086b9007a19ec40193bf0f3219841218d571a8e111424d42438182065c22886b904862d94222c0c107822d9a121c0c1007a11145b341978182207c01e8451032e04b408c9249048613b49f8850f15be351c60c8d6d1a52103c0c9825f0cb5090e060881f007a11440cb812d0d724efc121851b27be0f141e382ed10ea164a121c6870d4a1c920cbc6a5032e143c352857f0485114606084510a0b215c48c4451802a22a2166d0c312e5030619280c11731099e9d488c481830c945c6803d0d72030433d87e501ba2e7c4bf880a81830304386881f130e23c40fc890b0a121ec2060c32508a21a946688959103e1c3422882670a1e2bf461c86b90d4a19ec35f81970eaa04b492480c10599099e19282730e32099c282924912152566192895888a30c944ac84510f631a2401e86ad12f21fc2228c7b10e1a114440f495d8c5a4efa3d8c689007a18b435c93be8e1b0c9438647418a1213f466e470d8d721a2401e86a512da25744c387b10e4a1c345c784f30e824efa4bcca950d722e3c3a089888f63207c29287b1025a12bc72a8677091225e412682ee92ff189ca5a497381ca25ca4bcc7fd10a525ce29284af031e12240f8816692bb25b4344803d23661ab44ae87f092db207c0fc895880d7189c03549598d1225b435c803d002a25624b8c4851b9655a24b6c6a5023227ea4b4c4fd147d259e27e89c892cb164c175496187a614cc2704959972a2e3c5988b7906ae05da459c46119ad046608c88b3078a04ba47cc8f905a2480492b89592d91257635c867b152a440c5984959847a1f0a4abc1d702bd2556940891d277525465c7891517211bb61af835b158110c6048843081b71bb406d8a568863118c218494d88ce1d72166cde5059a364a4a2c62519e5241e1af835d1565215e1af835d15591b661ed83b5095918b648387188c0316a431644c38d0e1802254c68d09850ebe1ab86d886870ebc25442dd86860b72080c305020111162828444850f1aec143405f80be4a1232bc6b710ad086606b8218828f195c0a3493d859e34aa1bec7fd06f909a60158268927319ec571418586a606120e7c48b039d24de7428dac8bb724dc6b845d98d221762097c5db025d24de284850f18b124c602c9374925f240c7628162924f249c1b2835715e1249e6158359157124862d488da8eef04cc3bb84ae92332b641b28c1084cf099c57e490b986a0d9457d48438cde197a41bc69d0cea242c2c94141906e106c064814110852446284851514b5243e60a8e53277d11063528440921b1ff4168925702461eba398c0bd0e61242e1e98602905720acace413d8cf61e143f894d9277e19843448a291ac204f457449098c9e465430a91228d4f1a9c5498365165d1926621836106b62cc2323c6470c9121ae43596e11985241e00a88a280a700540298cb506ae3022482c90515e60d5c55d490586b20d9461648ff8d7a1ae469648fb8c4e175a47cc23b0e5123c609690c291df2dcc19389ea879f11fc2b383ce900b201455583571585088635b822091d758341b1835b15fd23a6a2c93b48cb328ec32c48e795462cfc0488ba68157044c51440938156155cae04045808a024a472c8e5156e0d6461448e586ca0d5c57748e18d722a042828ece91b31d0454a835d1519232e46588d386c60d8454648cb951e0d9459548c986ca30c20efc34503be23160a082ec8f0312d4a3687809183303465c48b7916e0d5c1aa8bf6916f303c1b08c96916319dc16a84e0825f0bac178812f0b2522a6454835d06a6303a454cd2306ae3042451d10f1956399c5fd480d99fa2e7a1bfc0c704da0dfa394c2d30e510dfe1bf93ba900b0d941ac8bf88fd71adc35c8d868f170f040f042cd859a097c0c983408eaf20dc9f8460d8c1a0d741ad8c088c1b30fc1b08cc6807b18343ab803d0c1a201201ec03d0c1a1d5e007880a807b183433d803d002a1d5c1fd84010a1e31fc7658e33101a2c7a3abc03d002a183433d818117ba2ea43f5963a807b00f4306800f16e60c9c4774291878a0b4c3f3403d8c1a1d5c3c5867b007a0fec27e84010a1e3a3463f8e33249e535c58f403d8f1619343c5860d001e07dc3ab867b07aa1e1440087b5259e00f41488d7a807b19ec3ab8801259e0c845ac8c09196a00f468f42919b0a30746528ae51a9a34bc14896c50322064c2a995691ae5227e47591191f0e0fdc7ca482581f220f240fc81f192a0c9c5b1481f9922276a40cc81906420c9c4ea481d8b261f9c1764819a9ba2d1a2bdc4830a92153c411857b1ecd203635c94d68f171e2c3068bb88f17)))) (q (q (ReplayFast.packedGroup 6 0x2e432a94b083c300dc0a38c330412170435a839302e305c44f4413d91f204f40f04393807a2fb20b8ca590ef904f64938db30279051e01b83cf040620cc0a3938b05d60bc40858393006e4804493938b05e2042c3028db302e23a6c73a847b10ad05c6b7b93be828f0f3c10480370b8205c40f7844b05d2015c08d823b08da08742478b1b028d123e2d4821d00de17dc2f881470756089447641479066051c01e8e411cea28e476641718b8200dc41983cf0412123c23686e1007a05c458d821c8dc325c4770448fa4ca046c167814b0b82082434f823b08da01bc10e444b9d8e063a1e7c20907931ad42e082b6841300dc104852d14b2112c9c5872910160bac90082f10cee4dd400f8051091e095c2ce8599079e4e7c1e443cfa4024e2c32a841b08410f262a5841f07923fe41e78a6314da159c542448f8896082429782eb0ce24bba225c2090a5e14b42e086af248219c4176859d047a3bdc09c803107b6098a210c9e9079f108c5d343c99446108c6a543938ce21abc5f68bb716e22f1401e868921710826104842084cf0d641e74209a1f2170435786712191016693f9281074100de02c896d006d05c68bd8fad07ca0fe44cb91a0812b0f2423683ab043900de02c80370d4a0cec297809502e2202c2e38621091e0f920b8c5c502e1067630a91aa82e300dc3528059067600f4297809522f63eb41f283f92342112c97f4147a2f63eb41fc846d2341034e018801f0271025602c803711f21a9430885a90a5e0cec49e8a59007a034c352833b02160252054c0b70151034e00588ef105627ba054c0c70411016602c80a9030e0bc2054d19b00b3016401b86a504060e14900938b007a1ae40ce8266812b00f435382b5028e2d9a02cc169006e00f4352839505c208ec11e83930b8207bc1008203012a0e147d6805901a6458c0b88a2b01521b8c882874b05f20cc20b8c2e128e605c4882912705f24d22069d01f072a0e7c90d9145224e034c3708a2a80b300dc01e823d040202543528203070a407c0b486b924ca05f42368059146a0c4431d946f28ea191ca1185e7920a243a02cc39f24364514893827700b10e4e01b86a521f10ad6344803d0d72099e35393be81fb15fc5de40a9a50224744aa825304ce032c1558d2708de191c5c3405981ae0e5417082f324ca0cc40be87490e9a427c39f92bb01520ad201bc5e7006e0bac178867514ae4dd402c85c6806f179c01b8a570a5e0cec52c823d11f225b44f6800b05d204e401880fd149e487c1c983db07c90e4e10285a92462296c1d092810caa0e4c4764a5ba8e60afc06582a111d9293e19d8a4e94b324bc16788a894af080c01b8385149f1ae451dcbf117762a9c5a18bdf0cfa0d94af54a3583aa4992515cfad26fe407a50bc80f1c99256602582f08bcf00dc30885c105d64e2c90082f10cee19c416a80ed0bce4dd4297833b125e007c028822f142e167c37c870718ee08142a78a2b1c9a2562515c2bf0196161a50bc2f126ea014402c833b0a5e285c4f9c0eb0412031c15f45e7806e18442e080ed05d619c433b82f1240204a42f38203070a27cc2df809b045e285e7268c61190228e462949f38b824e2c2f3820305e200dc17582d30ce219dc90092e9070a18442d481ef04024e7c1cf9383057e180c06591fd0b0a154470889311c71179e2e0842183120bc2076c2eb0ce219dc17885a908424dd400c801f23be03bc1d080ed20f91086101846c84f3179c037c3b7044a091a01bc06f006e490435a86af0ce20bac176805704f2066c09c803107b616741e4826284f301bc01b86af0ce20bb40c486b4820308ec3b8406f92da466c4f940378b82183c31d839505d60b4c9c58257056e19c433b82f124020b8408083a10312203c9cf817d01d614b49ba933f057e08bc2ce801f006e01642a5905301960a141ed842100de28bc4da889f141221141f08f7c80df01c450b842300de05bc45d8a2b166609e47f04101872a0bac9c582b70cee0bc490082e102020d1416e8a350a5a4dd400f803700b201441ed859d073e16642a58655084228ec7858023166528ee0388a37884605bc0468b32946b0bc40c482b694673d247a886151e8128be7a38f4b07c23d1250aca151eb90e4e15683929457416c94590b6942f0fe40b78c1a942b3d5c1f08f588dcb0cdc37289a48ef71dec1fc83ed21d91dee3bd90f4941f3fcc1fc8ff0807300ec01c8000941b3c4478b83e11e25227e7a98f5a84c7227c1314a099ed23e4c30a8f8881b305bc5038c1a80e30cdc3a586e300e24dfc06c901107ce4032503c3f907ce422249ac17502de24d202dc05900b60bc24fec9fd07f2101480749fda0360ffc80649f3856e062c17849b9917637440698f16936b3ea47cf86151ed926c67d08f6f0c2a3ed24d6c467085d26969d8937f223a00024ced0e52a59115e22b936a92b3280c6358959183d03be077939c8a772f245ba8bf50a762f524cac9ed17e22f245ba8bf50292189c8524991a35a44a430a919c931f189c19e497992f2144427b8a6692f329ec27f8e8e92e711b48d791a30c4e2fd24b8c1d10c76184448c91aa92db4ad496c82f08c8f191c8d591450c964682056d27f25d20baca7782f0814b02b4052493da4ca24f434f80fa92b3052484989319756103c5ea49198c122f9a478c68d2cfd1b06755845b0b09) (ReplayFast.packedGroup 6 0xd1406282dd0c2204a4236818907c100468808fa7203642648c2801123490b76308846d0a663bdc1bf40c5868a00dc062811b02520b74174827904921dd216ec12924020bac16982dd29661d4a16ec2eb0cee00dc34e83d3039f47bc16f40c5806e1a741a2853311ea16a413c80fb0c2e092402b805109c219e4900963507420b740e783671c9a03121a2c64d241e0d141d541a387a6068a1d5c2ed05aa0bc413c83939caa09321a2c64d292a0e4c17482d30ce2048c32680370fce0d1430883bd075605321dec6110246120c27084ab02990d1633a867109060f4c27084ab077a0e8420e88c5068a55a21c9c2eb024604d401b848304f21ebc1c9866d0b760f6426a86368b771844236824d078a098a2c3c2cf0a661caa21bc05b04c90cc62f88330880f4a74762815e833b46640ce9126880312ac77b429d853a1ba21fdc0cb01720afa1f7c9e713de27ac4ec89ed086e275a1f0c21d26b20dfe1f0837f080e0fec2008f8a87cb0f9487283ef133906ce8a290b3224e458c82781b3203d01b62c3806d07ce0fe48ab4587a29e3dec1f6914c8a7754cc28585151625136e11d85a90887136c3e580348873110c21c8f94884f109c824903e88971a9c4988b7517e22e245fa83710c3110a634e88c509d5085e785842907f20fb48999117042e433a214cf0b1ba222ec10b86f6818b274c59c8b35151a2cb435380c5165d0f861bf83e107fa0fd47d343e19f22100c8bb41d3a3d6074c23843d181924d321e4c3c908c2119c5d443c98e722f7204ac09513da143c4f243b58e9227a204ac5150a222f7a01bc3b5012a00dc17881f725b10ed604a8037024a4ad204ac03703fe00dc0fb8095023214b204ac3c901290ad684a90831e69025615a80370eee0ed40ff805b01290ed62df82b5856a00dc36681f7067607fc236837e856b00dc0fb82b5074717049c542b5806e09e409783a300ee0ed436681ff070a007c49786110bc60f4403b91fd03fe07ac0fd8585012e152415a842307c239144b98e4087c30c9c5b243a3806e07fc236437f88960dfc1fb83f91f590dfe7d183ff2341094e0548252839b0b44b64837f03990e1e1c393110c522f8a0a6c14d026a0552036cf7d07c23dfa01bc0370c9a25b403642b58afa0824333919e84131b8c53c8463148501b601b806d27160bac178827905220822130c9050afe23320f0c261056a418417e81e0856b353c2118a26841301b49c5820907460e84900803705d619dc25685990a460bc49cf95690caa1074407859d09da19344978421042a0ad45d5853b13d90e8e03682eb0cea171c104806d2716480410282bf019600dc1758677095a1664178939f2ad2148c20e86050c9a203c2ce84ed125e0e8c4828bf10afe2a242118e4687470824036938b2402081415f80cb006e0bac33b84ad0b320bc49cf95690a46107430282a1050a193440784290b3a0abc27682d304e224bc170804788420e8c5198a091e52227c02382fd0e3d0e8e10a83a3064e29744f74429806e01b417586770ce24e2c32683c3815a411c1d043a384c205bc17e89cf1496280c0488a0e84c3092c5858d9d18a638ac12f819320a108e660d8a070bf1085610a89d680e301c487f42259506108c720406d8b8a00dc1048e0b024601b42568487044a09e41264225895a19bc243867327fe382c1748123026a19343ec8103043e0e0c112858706ed01b611c803700da17041048e0b094e148c276880f05d208ec13085bb0d450df601e891917e109861be80370b5219e4340864d125e098c8fe85eb04c200f45d5842313d90df61368271016e031c065837c84c310844ca86f513621ab447783f90fee0374484406d8b8200dc1048e0b094e148c40782e9024619341ca82f3047208ec918863b0666098c1ee942d23fa032c05c80c9278609b415f8161084201b401189b1007a2eaa036d3b113fa01b401e83ff080a24c48b7406d8dea0fe48a091012246098403643338fbe21da11cc59d041108562118b64841300dc10482eb05e24e2c90094b3052208241758677006e12b410482eb006e0b4c178813527164804a59881d0c9a14c423688dd0d4a0e8c138892f092e0e54170920f0136183c1ee825701da00fc5178a0d042a010c11c87210e461d2c3b4833305fa306c7998429078517e6aa08f2e807f03b406c803e8413171410480370c9a483c1ee846f0b82098a13cc7fd296508262e2874d006e082409a812305d208ec2d48279095a19bc243821100de089405e86410bf109e63a6823b006e082409a82e902461b8413c477d878a20723bdc0b1017a0afa13cc27900ed1d3601b864d2bc614c23a4c9e513ba27ac4f188bf13dd1b8e230846714911b8601b864d10190cde4c289788413381425840719ec20fe4879403f866e1d2c371820900e24dfc01f45f79f4a42bc84b9337227d17c62f88f5d07fa43ba2f8c40307ea3d5a247cf8f2aa63e6201fc03f05fa3f72225d17b22e610147c643cf9e9a435c1f690d286630cc47af43938cf216ac29f4331a1e20fe487e4209a6920cc43a586e326fe3fdc1fc8ffa83c3249417d90670c2a41720b8c17105fa0be483b4171a0c6439a0a3d19b12b100de01b8959233600da076c77b142900de01b8209028e30cc0f082b7072605c410481e1056e18449c581471016480417880ed26ea007c03b83d70196)) (q (ReplayFast.packedGroup 6 0x25d202cc6292905011e3458434806f238c2a5401f81263ad42aa8e968023024c7644007828e001c0ff80070022499408f803710b649a49c58883017a02fc320801f007f170442a401f816202fc23a808b0ef61a8416788f50a6603142db85c30c22379c03b85e902ad004600381ff04f2001c09785ab003e00c401b82490232004492c82d10f9619e434c82de802300dc0389515027a09e4003812f003e01c401f81fb012e00cc1d0922d06ce00dc92f81eb080e11b4a8a93f509da183c12486990da616ac33c839505c20ba40df85bf0caa4d540838135099e58d4a048011076a0f2451b89b48023004402c8557008d041e2368135099e58d4a048106807f01c401b9515007e04f62e082f08207119c6a6403f80e209e4003812f055e00dca8a860527ea13b430782490d321b4c2d5867924be1a9408c839505c20ba40f58407101e0e7c0df85bf007e133cb1a940908da041c21083b50206108c4d68bad0aae2e8a083c3b508462e9201fc0331c5a11b4076806d007e2114517410397a62ee42168ba880e309e4003812f003e00dc124811903ee0b7c018869d12c1016672184231509011e03885f70f4a1184347868b1a910046713842314d9001e00880470742080c01b80070d420b3c0a592652716016418b821f1bf216a446d861680b300dc101938b059e22a43db85bd29c9011e01b80070d420e7c0814007808e004401b949f04f204f410183a1040a07cc203810724ae0bb486181df0cee19c47308df3086e016432a8007242e08f4b328471106e18440ce83e0820f004409e820303e6101c10283a104f2011c01b82e900ae08ec26d81a302723bdc07c8e61039a041c2ce81d2820f015c32a810683471df43db413d8022080c13c813d05da0b543388677008e495c008803721864af493f949f01d607cc37c82bf080e39841508df3086e485c11e80ef106e18441f09257033b13b410a842107de0c9c225413d87f6011c02b82e904f2004401b820309b603bc2e28107a93e18443db82630ad204e2023c2eb0cea19c433b82f12402004401b949f04f2011c10183a10786077c94e880f040a39846f984370f6e171c90b86050caa11c408384ed033a213c2a981a30895041e00880370f6e0e840ef8e610406527c09e86a7020e15fc2254047873e0bc4b67920105d60b4c71686710cee0a741fd82af04f219d40088037293e080c94e939f01d637cc73082bf086e0a1415087b7242e185c00f83d90d9e1814077804709da213c2a9819d03c2068e62484ed066214ec28a89110a120d943fa82f91435067652a8224808f0bac008803724020bc49cf8e610ce219dc94e8df3242e09e421b87b70406527c170813d03c2011c130413d806e0044a4f813c829b2ef45c58be113de2f5c3298aa882472ecc2ab8bb0820f2ef45c589ef17ae1c5c55440c580420224323819d1351016e1fd8368802300dc008938b24ca052c16786a100b6497c93a88550c2e22a418b85e10665016e01b80110d420b3c0a592652716016c1db80c5020e21946fa85330c2e22a48264107806e11b400892650296016c06282cf0d42048c083920d099617a41f04123859e185c45485ee818b0b3ca7281230a8d016e2368011271600dc062886524ca184402d40c5806e004435082cf0296499423680c50c9a4e5c13183a30021031606282cf1241031609c80290b0d004601b80110d321abc06285c1006e1a64357927524be0bc49ba801f241e183c1ec40c58022031401b869900d10316008803724ea497c236839505c24804178872926ea202c028825304e2031494e813581da08e410b82fd1659031601b925f13e502b66fa83d907a2139202dc26308020872008c0c5029a0044178925705da4af4a2882d500b60fec27493fd0159016ea2892bd07f6016c08084e9015b184423683c906fa406c8919195026a46a202dc61108da098a008c0c5029a1844056846d006e016c02b82e90022068c08d877b0eca13541f041a3827200c41fd83d880234af417480572b02068c08d877b0eca092433c81690c2211b410e84d909a2184423683c906fa00420d1c46d0a663bdc03b405b8c2211b490082eb296619d42e3805b1dee09940c4821c829b02b4062814d05e20bb433b80370d3a0b5416982dd24fe08f43bd883704024e0a0a6c0c5006e16a40a6805705d208ec3bd8442829b02b401b82eb029a18840d18ed8829b00dc34e80c505d64804056814d0252073c1e994b30b25073e01b80ad0d3a0bac33b81ce829b0b4c900846d0a6623d49ba88b1003e01441fd8e2d2aba106c1e491a3202e447c8c881358c2a239a056c3ab015a18440628037026a048c3bd8765054e0ba4148814c854f1dec24182eb049a0f1425684d50b7502b606280ad05e20bb416a877b072502b60628037026a243405682e9124102b617582d3006e02b41e994b30fcd02b61758675006e1a7432680ad0c060a841fd8640818b0d14236839505c20314178925705da0b4c1538611047a599435382df02d20f241f084ed04e236cc51d803d1f4e1b5c3728b3d0b222d0216fc61108da14cc1f042a7818a0bc402c8037018a0bb4178834505aa0b4c33b867105ba08f413c859307a6068c2e1966502d217241ca8837054e11b41e480ed11764b0c96992a30e7e1b744d289b885bb00dc29984e107a608f413c8034818b) (q (ReplayFast.packedGroup 6 0xebc1384063917a388202ac05504de004c1a2803d04c2018c214c2d706f61efc0d4866d29c909860098055068a09bc2c981a91b660ebc2b2844283530b5c1bd94230e22098202ac3450026081c1378203055e00f40d483af1b6601542bf93bf1cd61a142a98ec9135a3b720d4c2d706f6508cb2893d711aa1c440178033103606a41fd841b8b0a106c9e1426f868a1234214826e891b080c1a28429075e081c157803d0cf636cc2bf93bf0fca1a14b5d80dd1d92191476e4443807a4efa215c1d7062110a610380130d4a508c46a8ded0b5a0fba181c78102621d7a11bc5a908aa08b41184207840e0d1401e81ff002a07dc70688350afd081e11b83450026081c2d48359075e00f46d98443074208b41c182310afe10a470683030c7110a633d857f277e1a1c60a95eb1d210c0ea4685b70afe4efc343897a8583132c9f5426f875e00f421a42378026081c1a285a906b20ebc01e86a50cf636cc221857f277e19841d0822d013209bc11b895f1c9a1644af58c8284df042c8f7842b1c9a318a11bc099002616a4352803d068a36cc1d7848d077e08b4118857f1c1a4efc343867b00ba08dc18186eb031e14ac2d882c0846f19ec5e5869f05b636cc0ad818f098210a411b826f0b63268cb1d8952875f20141d783630de1123633d857f10064efc3cc866109362ef2221c03d068a081c00985a906b21234138c203086908c616c823084df110c01a867707a613aa116c69f251a1c44138826f23a208bc11680cb0b62427426e865e86b31a7c16b837b2846594407f87111c5e231c84e420786b207fc10345b98c2201e41e283c70b7211dca72853107b60872031cdb300c516de241851b0d42056c1dc458789064f6c3ff8586815302a41374593a186173c24185170b0f039c4438136840f00541a2803d0cf607dc6d985150fe21fdc06e8785002a081c0294155803a00bc6f6815480ab36cc2b28055075e4efa1acc6a5002658fc2c340638cf6015428a83af25cd01562c8805500c60d6447284671325164614c857f1925013e0ad818f1eea013c6e145878c220d1401e83a1251a02646d9848d000601562bf8055277d12361ea848d100915a60ad851f0c01024e2b2867b2906024c3fa453389fa3a4228ad4d929ce211a272c1f711e91366a11965128ea580418844358afe3832213c51512cd08a628a896882ef0d14101808f8a123aba009c4d9068a00f421380130452023c00a88b711fe19ec401857f0f7605da114c42700261a9466a867b084e136400a8345002622dc47f88030f7600f42bf81778ad210d44948d50802713642138345007a0c9c19081770b0e005419086890cf61ab43f88013002a32cc029878482ef0d1421384d9002a0c846598689007a05da009ccb3277e1ab400984e50a6505de5aa8b4f106a05da047c229236a493c287808e8b0f10b4927850f141515a66528d8b183a0d842bf4207840e0d541b08c2703d230ac4a28c24840f2d640098533128a081a2a3c6311a0114ee62e8c7d18560d540bb453397fa0d5c65640138026300a274c4fd175d13963fc87bb125113861b18361155912ae28484aa89b73a045aa44d9884e0d1426c84d19cbe0c8426844d9807a136419088d30afe2dda26cc34516560d1401e8a8f06ca15fc5af44d5966e440c54d44d18a1e2db2213c427068a080c40c44cf96e60c845ad448d891a0d8c1b083a1157e0d9cace44cb81ce0502255c4ab06c60d8455944ab97fe0d9456444958a2a12541b18361137d12564f883651381112e287844b156a0d84566444b86ca112a246cb5906c65b945ac444b86c6300a21bc67b0f0a15fc35c8e4288631e4c3b3867b0f0a15fc332849b18c62c542188e14886b2c04687442d8a1e2502213c345130d1086622832b0e810f461e8818e8827126c2bf840688231d0c3c244079bae39ec63184131c290d169c5834482b3093c1189679133605649e3440193d2274c4f389eb042627621f7c6110b8d02966e98b9e8127024c31480a486b30d644648af686b30d5c1ac8abe87a3075c0b343c3ab421d6a1dec9df122a27821d5c68708210e4e014802d09290df65538bab01222d0a1b4c81f197d0d265998b4119e62cea1a2c00701810cde5c38b81170a2e0c4a28b7a8667278427989de85d31cbc5984285850a2c141ac8d9885bf148c93142dd8d761af451642a78a221d1214ecf0107323bea148c567003d0a161af835315e909e61e287e684db13f4287896a84cb003c9df41cf801e073a130c8510695060e0c18310839f4efc3428687088a0cbc530415782ae31040ab81ce8497031c1368b0c82d70d2458683908047109c011816b0495096e7c1915307f24582129c0cb04b508e68428f3707ce423210fc4ed27260cda097c239043e04ba11cd14d1ef60fc48a842258b3a04d210fc3fd07c63df210bc3ff080a453a0b6c16d0df90856065962283c31234b4641df83be574caee41999b5206641b88cdb1b21077e73d95a91ced007e35b92b68023007c00841d392b610147d88f98839f0d7c55e41cd8d6e1aec6bb41a39f0645841f6915a833b14a415b41799b4232341b5836d1a4905ce483890a82af0d941ae8b04827b44548988277201504d609a907702de3e0209ac17302f23caa046cf0b02de0232097cf8107ce4562083cac50855031635b88e080e324cc4b1899f09de) (ReplayFast.packedGroup 6 0x1a9464385df105e1a7c2d4803d0cf60b5cb6188231a2e13f4a6c87f70fe603741b980c512fe151c1958062818b1c640fc862c80d7000c1a286a500d620ba051ce2f091605da035c003068a1a9464383730bbe031401e80a30d0609bc035860c818b000c1a2803d0e3236fc28486a506e61ae46df867b277e201c3308795018a1204264404f820a04c4027924f00060d1401e86a506e61ae40fc862d04d904c60988003068a08a4109813180060d14352882f068a000c0a08013007a1a941b9861104620fbc35c81550cea37ec098820712b9084e0278003068a028e0fc80a2840f07e40274141868a000c1df804f002600f40a0862d002a028c10993bf0d0a081caff8ce2828309840a088a3077e07e410f4141828209860fc82298a12224a0a0c6a505ae0efc0fc8a130a2a050410fc207112505063f791c30fe21f2449d8d7510d5018e3188dea809f000c1a286a5105e013c001801300c60502109ccb30656182a0a0c345007a49b409882610281018e00183450026013c10f803d04e2084c031813115a21c0c47581bd160e118c31585a309fa263c9488827072e154c206840f27863762109c6b70d7208a2031c1310cf61f9440080dd2386084c1958b59186e018c27e8cf880c7018c1cc94068427084c51842718006004c1a2804f043e04c401e81418d5a1fc43f787c923860504137d3bf0afe1ae4b0492d484db1a9468b819718a109868d9832b085908c64a78880845313f474e421fa4da164a109c4fd1bbe37744148dba840f19ec10387f10d5a197492242078f2610420decb032b2d05de18284ea82832b4458388e906a223aa027c04f00060d144498509009e000c1a2803d0e321a942bf8a1282631a1c342885f0889031624d849d1cae04541e08af8809f000c1a28719007a013c051857f018a197434296bb1ce217d476440c58d5a04c49df87f108620602051c6a519fd013e027836700060d1438c8013007a0314350815b0df606ec05181410d5219ec3f2880101ba470c3638509080d050628481de814706ec35293bf0d061a144048a6a809f000c1a28013007a1a9402780c5014633fc06287190cf615fc9eb82d71b6601549df87db0d0a196c6fe40c5884203142b2871902631ab43f893bf086e0f04540411d8d4a1b0a051c56907dd013e02783bf00060d1401e86a50146013c6f6800300261e3c672404fa43e37b41a28607077e000c009803d018a056c28f80a1009d028e1c280a2820b000c1a2882c818b10842b286ad0fee03743f887930e32104c33293be81471a946df8d170786321a01bc48527d64e7c01b409384262fba047c67309bd01561d787848007015427680030d4a07fc009808f03ee0472047c6a509c9000e001805509da004c352808f018a024c41d8985085238c405181048243120c1e2888701dd04163508483016a0fec1dc858302ba534c08285a904620f4c25683c70069041630883d9078a0b9a077c3c7078a1ec2070cb1b13561172051c75727e24ffc1d681408127015406283450896023c00182af09da004c01e80b50146038435b809300c6143c5ee40a382b6028c30096c2818b023c001805509da004c1a2877b01de0fec2cf8539073e0c444cd84af0ffe4852047c055068a023c1a280550956000c157803d0d4a080c75980c514e61104031c6270209000e031800300aa13b400986a503ee07fc08ec83b130a087c9ed83c7078a04843d8400380c601542768013068a000c08e883b130a10a42418587046e12b208ec00300aa0d14009806309da04740988c47084e08a4048870d1b66125433d8177046e12d408581bc82ef000c02a83450026018c276811d0262311c2138229012236cc04c803d0d4a19ec37f863b0c220b9c8039021077e192ca6b4131a186173c3db8593026e00a411b411daca207cc3ac84af0ffe5882070c50f0a65024e2878bda8007004c02a84ed00c607bc101963f01460e841b3928d000616a4118826d046e12b4243811d0969000e352801309da028c6d98345089600f431d861105ce5324001893708a215f404989ab191e31b44c840a38ba216dcb1a875680c70154352806303fe1392031c6a50026015403183450cf6028c7598c750bb6367c165963d26b9028e0bb805480c70b5c1bd94232ca21c4403188f527ae0e12031c4ed04060cec350830706350156352805500c609841038013002a11b43bd827103ee028c070946d012e007409895470605028e05a877b002a09bc0d78e85014649dc918802f003600c415c85cd0d4214c2137c0b507f61dec00a8e31038a07ec1cf813102420afc98787650542266c188826f0f0e12b426b962f07dd09c63bd83fb03d609c424283c50f0e12b472a8015273e50241cf8539086509c628284770776106a137c5b904621152130c055040e0abc1a2803d00c609bc2bf82611c1909be00a8db300a6230452e868316b20d8429d42618026015403180151b6600f410382af0cf61f949df857f04de0374138406383fe015600980550b52081c1ac8e3104620d141d782af007a19ec6d9806304c21f949df857f01ba09c43bd86391c1909c63438c151c4219147484063802601542d483591b660d141d78207055e00f42bf8261277e1a1c031843504df1dec1fd826e80c719ec03185e684df0e7c07581ef261e3392130c03d068a015400985a906b2))))) (q (q (q (ReplayFast.packedGroup 6 0x19c1ae806d0c1217b418a8be880db119c4a195fb0fc5019e2338067166d00462f9801100da18245cb406d88ce01b44518719117221aca948367008d01b62338949173d019e5a28b3d00c7157402e401188ce004445c8de3050e37ba004c6290d16182435b80630cfa0c1400f94830fca1e1423480dd04861944495892d066a0a2c004874680c733846e6867f07a501762c6940f2bc1004623386b700ba1824435801080bb01744358783134d017635b830500230044956405b8c521bca027c705006d011633f8302806f003434d803724ea4bbc1d685ed0bca0ec431680450c120c5a022c467060a0c5a01bc00d0c5a0eb413e85e508ce0fbc1d886b70d361abc30280370aba0eea01bc42f255a0ac433f8b4a802f1824182400d86f221542e0800d03ee0034032801710aa498c29681eb09da1814352895f03f600dc1fd805b13424c3cb41899b06220b1c0a184d309ae01142a581911b6620d42f6878510021f6c96787c7066e024c1a0804f04be2e9cb1d8bda808b0e5402283bf042636cc41a83b50f0a200440387090f6a1f6c3e387950126018c02e817500d90176a48817b179a0fe4a664045842636cc41a83b50f0a200440387db0f8e1e5404980632aa2544c5a94037801a07ec931801710aa14b40f5869b07420e0406680370b1615e42d980a2806f0194931895f074211b4946863b0a5a1a6c022805d011e342473e8067038600da033c1c52c32107c1ac405d89a6135c146815308b90116931885508da257c296869b0b6a165c1468037876a0f240574017801a498c28c838524c6146403281eb07420e040fd80cd002e0f1c01b401787420194946926312be0e0431d851903d606c41ca869b0d4a0bcc2be81af011e11b4070825524ee005c253880f033e0ed40468b3b168a333c0224017896629c41ab801d1bf10036006925f0d365314931835103de01741fd801703060804987405da4c61a6c0068351298a497c1d0801786ce36cc1d785ed0fca20043e691c301260ee41c39482801b27cc907841b07060e04032885524c613b434d82f312be0cfc006852d0276005c0478d09034e483c19f935506ce0ebc02e848b127e36cc2f687e50f9a100404682a716750176907846f067e18142c180a9019e36ac1d783bf0b0213ac23c805d28ee048c0a6405d9b560a4ca3b81de802f057414685b500ba1d92006d26312be106c907838107060cfc237935500ca0e5435282f30a320f1c1ee800d01520b040d5841d002e0364149843b0471005e931895f07020e0c19f83c70a320c240338016883727cc1d041838306498a133c67f04cd024e5a2809317e5084e33e841a819f18ec6d985ed029a01543da87db1026084c027958f019d106e33f88f2878f498c42a85b5078d018e5dc8ba100c62ed21e3c69b078e12941e287d0882703c45dd437b8c760dea07bc69f01ed0dee0e8914a81ff0dec07f84d8882355bcb6d4407822a2eea1f7c9d316560ca459843d9971a27741948b4c8787278c5c9832916a508de1e18b4e82ff1ac40bf823687ab13bc5de4237859e08dc24943d38d6e0d6c1834317862e2e5a1e1cb8f0652277a1ddcb5113c20ca45c843b98d161a345e143b194be2e7a18bc9e706522d5a18acbd917860c5c5da41619c061f7c98c8315018e0582153cb41151a0a9c597427d84fa0ec419484f713c10ec628889da875b27945aa832917290b6e1228083810637e4adf8e0281070c54189808300cd095634d802f04aa0b6a1c2c1eb03f60c364d0830c86b30ed4211808d16650b662ab8bca829f1a6c0a78255085601d20a7c02f05b2053a186c3a100ea0fec987428d899a0c32140c0e70a89029e79380d1206240bc0538f2681db55bc0ff96db15a901b60368a2f01da0b94422404588da0a041ac8f8f1ef23c647d28fb30c960a34022435982de41947f1906f0512235a140c46d050108e611a863b052608e41ac81c9070a05bc7a78f790f663c621c2c33525564a921acd0ad21560f9c79f40d98cce03642118f0b18aa1aac6254281866a08243a39121273243fa0d7c1af02c2019c2448281096501d663d807485273ecc86d90a3216a452406b8292829f053c18a42438fb6204c12143578d3619cc33b87d881474ff405141e5933631c4188891303ca152a1a8c2d706f643aa1a4c701196e0d8c57a4345868a302c1ab8cb6868b0d841aa8c2e867711ec430431b8d6e3302173c2e712990c5e27787ec860f1a2c31487e50762520a182c6b70c525222121c62904850c0e35b883885cf1f042ec42bf88c2172a15cc50308f6157493342438486563a157c8df09f2245c4be885904ce268a150cb2b065a274a132c6830d6e099207bd67901ee380a138c50909d109be1958b5b12862caa136d5cf16b10986167802901761cc478642378fbe0c5a114c6830d0e2f2a10fc9eb065a2d6a050c38f0141024e5f480931715084e5e993f317b9081eb148b5882ef119c2ca41558aba2c5a035c5170dde15d403541419d5e13cc28689e0826312dc26140cf8276033a08ec6770e6903c627a80f080a7014c1ea41058bbe2eaa072c04b01c90316346843e80d71eb49f840178966017400b40638c5252d2027cb41167a18a41a44013868a000c009804f00d608c4352803d00c6031428784fd18a2345c11b87b6818b228c08e40638026000c027806b068a) (ReplayFast.packedGroup 6 0x405f80bb016202f4a7494eb0116021c26083110b0a154401683df003201cc042808910aa11d41cf803f0b7e03640224001802e003c00085a90329005e000800f2716052c11d80350545003e007869f00020b3c00b808d00d648c404785a9025249a408e811b00de020c3ea938b1d5648740be8024811f16a4167823b24020562041c60500d60004007869f011a005c08d812d059e48c4977812924d2042c2d4811d092201bc04783130c060d9c31180830cf608a413887e10d5a1fcc5548b4503760e9a041c15718ca020a047d38b059e094490e938f03a9005e007869f0b520004167808d01ee093c047938b00ae124400b92b5246203ec037834307c9023e1d18000802f000400782cf011a03dc12783790a5e216c1d287e6801f023c000801724d24e2c1679265023e058434d885b00d6003c280832f0665003e9c59269059e499408f8161001e1a04085885b0d5a1fc43c983bd065e2542047c001002e49a49c582cf24ca047c0b0869b00d60282041c901020e2eea00bc001011a042c003808f002e19ec007856504e2020c31786ad0fe21e4c48a84d4810705cc07e4017811e0004003808302ae005a047c001000e023c046823d0476020c096821104f2028c05284ad09da1adc46c81ce8147001c050c611057a1c2c5f8891906f502666d9827301310276139801797762e745f88bf517ce19f43048016813308a49df40838002023434d8083059e0b6c0bf938a81071a6c16787a324ca020c11d938a811f4e2c000408da4ca0002035c0070001019e336808e80cb18a423d83cd0d224cec6f086c50f2e1e442b684690ef21f148e1879d08160274ac795d7098d01766df8bba80b319046ff405380a62fc2022c0452de500d633985ab0069013e2ab8154806b1a8423b888d0069011624783ed07f245a2021c0a317bd008e01193f2804b184c0504023a4a6524200bc6b7060d000e2ae846700b900060018001002e008c28f81090025008e00b800303f2008c38c80011a2e1a9427e800f0d85008e0538017800220b400181ff0002232c70686830d6e003c0018023004a01ac00b40258026385c01284ed0a6e0502012c1a9075e099470640238002383434186b7001e03fc1d793bf102213b400080030a123abc0128586802f3abc28493be8003008c0008003002e527c0fc882e802f000c00b81f90045005e0008003105e0ec41f7869b0d621abc16f84ed0c0a183c11b85e5062e010c1dd85670786005c23183d8802f18a4345833d0c9e0d9c3ee81e50f7a005a021c6292bc2205440b87a101ba540c2d28b908047010c000800300463ff464386b7154e2d0c38c82bd0e162fc408280910b52118c02280e31dda0a0c45e94d7046618143a84045a006013ca6496650f9d010e000800300463ff464387190089008e38c882f07621a6ca4f86b10d5e0b7c35b860f046e17944c48813105e08ac0a783672b1e0c5a000c00303fe000c101800300ca008c012813b008617f40008b42804b16a486185cf0906039c3b64023800601942d4869f004602d41fd8025040a268498783108047000c0218065013206a45a185a90d3e07cc01183a1004a4a3410292ff00f622742e0808c8047000c02180ed00b2019404c800303e606a40218b430b521a7c102807b004a08b4046927b0b821714033841f10ba4bdc4f680231755023604689ec814f080c001400181320004553809117550196021800301da01145fa405993da2f245fa86b708262a9a022c6b716ba2f9c5f88bab0cfe0112021c00303fe000c7fe949f03e6081418692630b3a21540f98ffd05be527c2e085ed00ca36cc04c926310aa257c09d83af06f21a6c17985b30b7e0e84946802506ce0e0412a86f90086036c31a80df07720162021c63b019a000436d804311ce2d142e980a6819b1b9c988903a8153145c09087b6808b182431480f480132fd45f88bc917ce01145ae4003800600245ee40a396aa0cb44f2405397360cac5ad40098012143c007800317e653643fb80dd00a609bc5cd40538012003c287800317e653643f886b7043e014c33d829b106a1e12029c009001e000c0c0850f182a014c9df409589ee118418d4093a46a5242004c00300122fc2036c1d31b01019e2428066809f3be46274003809e00246288bdf16aa2cec196836113ca01b45e08b5516760d840078be10afe13b4084800280db003c27e857f17c1019eb5a8222809f0024027864900ce24e464340678012013c5a18b5d0cfe2e742338bf51a3604343138372809f013c033809500da24e4706829b1b66024a04ac04f00ce1a8404a8483002649ec70b853f01de12ca04ac1bb0a1e003c049883505ae0a6c1508e0d1d5e0d84a6c853d16a5024e287867b2bd5019e027800f0a1e119c033806d12722f2c110819680db20d486e88ca80cf06ec0338b5f168a2f2c1b0819680cf333cb56404f80122d745a183611a36013c5dd85f51755013e5a183610cfe2fd40088be70b52119c0278bc91a361a84b61806703de493c2e885b72c6a15ea033c67f012a57aa027c4f706362fd201bc60905cd005e120809c8023119c00b400980122f740048037009e0de492f8bc717722fcc5f2800d8a06157413a82b8801300dc0b4800d0d4a0bcc0088be106f2013c3d5800917b1004601b925f009e00341bc80110a0613dc5d740118022)) (q (ReplayFast.packedGroup 6 0x8600080490d5e07fc338802100da39cc92b402180921abc34b802903fe000477880b90042011401f8b1b009d008635786970cda1ad4778802123e20132036c00119090136131927d0b8d01260ff8070805300040ff8214800b0004002802903fe0e2a014c0050d5e19c40ff8001182632140149256800b1abc338800103fe00144a3834b038e495c642400583fe012435786b5056602f477883dd00021e340268005007d01360ff80490d5e1ad415980bd1de20f74000804d015e05b40cc8659079a24d481e8f20809b3bc415986b509da1abc05e83dd009207b40fe898103fe06c4340810b03864e7c829800100da00fc0268658807f068c01f915707e63dfa026c263077e08d4000819902f211ec1e6849f0f221e74263816f028a356c78984391f2a3cf4304807d01aa3cb436f8f73082e3daa024c6b523e21abc336802fa5b2171a00ec001099d002e00e800b01c20114873804b1f0200bc15e912e805f035c144929d273e41dc99a90a6803b002c9dd92010f12495c900805700160b44070801d225e437c17c829516c62ddc1b7804b253a39cc7bb906d02de4a6c068809b2009007600595750322495c08582d101c200741cc829d07363bfc94e8e7302e22a448c781b6803b495c005957501c22d8c0b881dd26e603049fa8b9c80170e2c005801d24ae4924609920100ae085495c84710b820f82015c0db26210076609838b0016495c168802880372d5c5cb831d16dd002e0058c13042a089c0ec8391053e4794024804d01f5002e04380e7054a0a7c0058c85005600bc00d801c805f039c152829f0016304c11f80f5012e3932015c02b047e285c07a402b80ae014407d401da7ea0f42005c0e7018e007401780ed02d2057c005802b026d03b6077861f005e007407080e7018e021c1c58c13042a03b2077c02f003a038407380c7010e0e2c609821513aa03b69fa83d10d621ad4337866d04d200ac39d813e805700cc015801d037e1b52070c0e10552039e0ec839081c3038407382b701ce0384076891d01de36f407a40ef808a03dc07740fb9c9a03d207bc91d1d2503d65958b2d063a2cc2077c0e12852095a073c0e701c324744fd80e127760114077927f225e144c05b911301ea09dc964900881df27ec48e80e1277601140778dbd01eb0ba45a140ef9d764ba2076d4292b01039ea14957e81c30e2c940920081b718a43138be281b304ec09c80572401033e126813e819b0c745a740bf8bf617fc22c9442817b1a5c34e852e81772a645a7810f13bd02d6207861881631a3c1b896f0815b00045af831f16ed029e2ae950d0bad02965a8831f13c1028e0008b6881432f241908b50813f008458d83db132e00c40b182b4813b14d42be4099882255bc56a408f83ee2a7a046c4830a321a6469b84af078a02b4185408b879e409c20183e91e8d02265ba8c1716b9021e00089fa810b328464e8067193d020e5a8831d16d101d67cb84bb1e5d01ce5ce8b8906d62fd2038c00106d101be00080c080d711ec278848080cf13bc2ae94110bad01662f1945480ab1c9c83784b920d500a604f8e6e803300640148138809f096c10b8f7f07ee3dea022cb611a81010e48e816b05524eea01fc40507d63df201acb2d06462cc2012c9df13c213c4012402d96c605245c8402585ba276c4f089d913c627744ef835308fe1202010c3dd07b602e44b7401785020f6a009c44f0c85003e1b1804e8013116c9964001800200240078013002e1cc49f140178002003c0098009002e3ff439888a7111e0b3c010808b010e009401682710e1e48c40a18479072652941d5402d804a003c0008013001249a400b8ffd0ffa008404e827101310096009800f0002002400b8ffd05761cc493487fd004202140448087291a1e9c096852510a612d42e181b3004a13f444740258042021404489bb123e233c1b5813c802f00040078013001249a4a3f4013800e003e004800f0026000492f80168027003c004800100263ff400b4013801e000405f80bd005a005c1eb80590002003c1a680130001005e11888a6801f002400b8379004a07dc000801901624794101800f1c02056c043965112360084014813f031e13b401a88ad29b21fc448d88af0f0900d61a489b72bd6267a007c00f000100960048203001207dc004801706f2000401280711c02021cb28891b004200d445694d900aa1fc201ac8fd12ea218c19d8962804b0004043965112360084a4681f7004a19ec44788ad0d0e06b415793bf238a0a64313935a804b247c47e897510c626ec133898a802f00241018001010e5944009400f817652342db40098002003c05d8009002e0b3c34f826124621ff4012938b09ba02fc05e86410b821f5200bc2cf000202fc05e80bb016200a4a7487310631003e00480010ade1a6c9778009000215bc05d80b1001e527c107400f801200042b780b1017e02ec05e94e929d601d41ab80672d620e3a004c00100120de4003800e8013001c000800f001200040439651293e004e05880bf08ea02f431f80891136226445088ad112a21a43158467224900260008009001f21bc410832d114d00260008029003200240ff8137017e02ec05880bd29d253ac26080870116153cb289263084a13b4410887b1122212c38b888a8013000400c80872ca200ac0078043047e22bc0098008801f) (q (ReplayFast.packedGroup 6 0x44c931810d03ee2892086c62900cd0216358867105da50a49fa9263158232a465181ff194a18a4042404d8d6219c408582ed28524fd4931804d021a275464e8c9f1952328c101800d16a9043693186b10ce2042c176804d28524fd408a8d531ac2356450d820302132ecc0688d5c81f315742aa8d6127e235da06cc0f9273e06fc06c410780022db2082c55d130503be27b831a81a313dc00140a986c2201a046c3712031016e02d808d13a9016e02d800713b60d744e9408d80b60d844e9405b805e27bc4ee86b70152278402d806b13bd016e04680950d1a148c23180d100b6279c34b860f12ed034604685530ace167c1bb89e308924f0a054c08d012a208406884830f6e173c4ee89ef078a118c07789ed0d323bc4302860f0b6a279c2a1804713b20dc405489d681df1a9401740d1805e277c33e809501a2118c4ee40d1811a3bc430789e70c0a025418289ee811b02544f2802f01de119c30789e701a20234296860509da27a43ae86250b461f8c41387bb081a16342a993ad13c6155c4f740ef811a066c01740d1812a03444f0802f2852279c04689df13ca13bc00189ee81a34fd4017408d805e2084068808d13c1034604a89ef01a2279423380a713d1023628c94290119039e00389d481a303444f7408d9a6e048404640d1805e279427680950412039c4ea94290cfe279c008868b00b60d8c1aa85530aae26f406889d881cf046406bc007041503464a589e2812b007406a925f178e033c5ad80d7154a0d8c0688bdd0cfe2fcc04a8ba881af033c5ad800116e6035c0678b5b03ee03ba00ecbf1019e007206dc0cf01de2d6a06bc31f13d503564f5800101aa2dca067c00116e6001c5cd80e701a22f7406d8bf1020a2e1c9248bb924ae046c09482d1000e2e6c06b800116e622843b280cf03c22f1c2738bf2820b03445ee8105021604b45dc8ba90a0634341e0951a819f033c4b241058d7a036c5f880d117ba001c5cd80d7154a0d7c1768671298a1dfc5dc40d7800e2e6c0008b7301b62fc406b813305da0c8c33b866913d5035e0688bdd000e2e6c5dc867d0a06035c4f59259170e1af41a980d1175258ec5ee40d7800e035a06dc0db000e2e6a073c32313d503460008b7301a22e6c19180e713d5040e00081ca81ff0f0415f40fd8002234207dc609129903de000872481eb000462f40ef8002576a076c01d1a39039e0688b9b00021cb40738b5b0a520adc2e0941a81cf000406895da81af2e6c19180d681b700048d840d18ff6034406bc00116e5034618f80d081ab0c8c18f8b9b01a3001c5ad40c18002136a05ec00116da09fc5aa40afa62200ac38940a78c4e029a04dc077095a4ffc1c6406f800e01ba04bc00700020112044d6a710620d1a03cc169005f01c4003806c802f005c000800516d900860008b66802f00840038016804b35442328d8a802f01b4357866d002e01e40174017800201b401286b5000a066c21e8097011213b4920878d015e0b0c40782630fd60ecc00b8423002a326c6a688b70cfe57aa04bc00508d90226230810280430084016c00116ed008601680210cfe19f40448071000a000404b8c9d087a02f42ae846118b611bc0fa8f06812f000404b402d80022d92010c08900e20094016809b0652008405ec001087a046464f4021804201c204dc071000a000469a843d033500b6044802509f615742c787b50f260004634809b1a660464016409b89f6157434687a50d6e0e5cb1b409782322d9a044c005041501ee000861e805b187c64c4025804a000450c8001005a1ad42768a29000a287c21e8a1d08c2029c51180010c4e2892032c4ef0d6e19f4b1b402d804a00860cd8005800200840168005144e3bc435a82b30d5e1a5c5148a1d09da286c510807b00ca289203dc3c114310016010800500f600b44e786af0d2e272c77889c9079a1a0415989c713a227146348049139901ee010807b01123bc415986af0d2e29145268a3f147a19f423d89f506ca291ca3482f51fd50226010802580e2001c01240658c12019203dc02d004201ec5018ef105661abc34b8a0513f227dc34089ff18d20f340248a0080f7025c35b808900f5025e01089ee811300b4010867d13da0acc4ef407b86ca00b401088030f3227b477882b313c231a44ef402d8d4a01c400386a5004a00860108ef1005a01b60008819011100b60108ef10053001c038402180520084000802d10322dd2016c007005900a6010802d063e0c9c0038b5c80430014000802115220004159802d000e008492086af0cde1ad42768b4700022da45b78b6716ee523c3c8879b0f3a1c74a818d070aa600a45b5404f80022cb2026c111021e3272010c005056600b400386af0d021ad42769241004101263c891c30f2e1f1430486290d8e0be42ee4021863e2a3c5ab80a500422d3a016c005000201c435a82b30d5e1a5c276866f0d0201241918a9517222e5c5c7802d291e0f3423d8388809300045b48a9116de2d9c5bb8b63291e0d7c1e681110f221e6c3ce871d239e12a40db8553116a2daa014c54b03220dd2010c47b291e05241e68388800b00840ff80710d6a16740024025800220645088559144d00860ff80290042032c064844d089200040388ef1056608540b286af0cde19c42a4806d05d6009401fd3b702d500960008045044a0092014c0b900f5) (ReplayFast.packedGroup 6 0x33e34684bb2495010606780071726001c020800117ae2e8c5b584630d1e0db41d4862717a1037e06f8b9306be2a7206fc007153a0d8c5a940db83ce0e4206acdb71b6a189c6d8402785f6009a05dc0eb04190016a0d8004814b02945aa40ad86462e3a055c5c1000902a6009805a806300c410c405f8062017a053c51320f5029623388b28143497c073409fa98a04b4a05406b8d6e01aa048c527001d023e0688bd6811700045b540818a46003a03fc00106422daa03eca51063e355203dcd45063e2902020c041167101e62038b5c80ef0284051406d8d1e1fa2034c465014d019e33e86be809f23dc9fd8fe701ba169a026ccd915aa02446054031800221cc0268325006101360268031806221fa026c8670062013415880da809b0004439804d06be01fc03e8081063a21b4455836d030a0e7443c876124ae1c5408581b4809b21244528031009a06e417882ed0ce201a2026c1b902660494085805b10ce2214455888910fe0d7435b850b0f15012e00989d48087497c02d4031800e06e200bc2d10085004e009831f002e01e40b48b5901aa00c43dc80dd01f6012a00bc013063e01e400b804babc62d5a00bc013063e01e45aa949f16a2012c0078523169e11ec276869502920f34263879f0f26523c0ff8a8e8027004c03380012bc62dba009c169009a019c009806d293e013c00b8605000202b45b48b67291e1e5c3e288f116e101b6291800f00f5004e026816900f6019c0b4804d002613b402783630cfe00045b680ad01aa1adca268b64809f019c036800116ca02b40b48b6d009e2da406880d4809f012c00080ad0d6e013400984ed0cfe49d45b381130782128c3ca80a9009d01b6000804b03fe2a42033c16900d901360008b46809700040b48c84809349d4927802e806f26cc0988ea280671a4434a8b6e806314440bb4025843a2c6c1bf400f800e004c9318b4727ea003c0098b50801f00c404a80250026003c05589d48063004c5af400f804a003ca1493f524c605a4052816902920f3427f809f2116240c8224013812a019c009926316ee0094009867f24c600c40688037004a18a435a86050d621a04019403786c213840ff8c1880671adc41f8785109900c600993f524c62da2009c02500264fd40188bcb006e2fba018c025002619fc9fa80d1166e0d84008401385c2009400786b10d0219bc9fa831f002600cc018804b17662f041e6804909e2596a019c08f17c100c6101831f00b5004e012942927ea498c00980310c521c4a009c00f0d6219bca1486b527ea498c02c80e900ee004c22782ad055611d409781ff095a080c17d82f902761e348114031806200cc8c6917d07ce3eba019c03322da0fc47c9403387c60ff47ce403187b6265c1ee803300620324198816705fa421c85083f5213500ce1ed83dd0066094a025c04b09610096026942917b250a40458be5004a19fca1493f517862fa423380ee81170134012942903d10136358866f009a12b4033c5bf0d6901360ff8025001e50a49fa8bb517d22f0c35b804d06c62a82026c4f107950096003942916ad003e35886712852042c176800f009a03e40128d1519c6022c0ff8b5504da019a045c00f0d6219c408582ed285203e40128ce3009a037c68a820316aa03fc669402581f200940fb800f2852225c5da402581f2003ca1480251c1e044c522402581f2003c358867102160bb4a1480df03fe0134012831f14a629fc07f8a74809b003c358810b0cde50a49fa804d095e393a026c6b10ce2042c17693f52852003c678811502262c640fb8a60801f4fd4a14810b0d6219bc35a867105da01340078baf09622c6c212846d0b861cdc5a882e50115003e02686b10ce2042c176800f036204245de80bb04062ecc06880948213003c358867102160bb4337842527e204245f08b5f175a2f5c33f82e302360252084c6b10cde4fc4212867105da1a0404a862901a22d545e6867f06c60a42007c109021a0134358867102160bb435a86050d0219bc9fa8a99084a4fc454f8a8f152e003c04a410d809a0094358867102160bb433784af03ee2d3c18f89de82130134358810b0cde12bc5de404d8212044c08a804d13de07dc5544109809a1ac4338810b05da2d7a026c04d021207fc358867102160bb45478111011d04260268113011f080c02d404da7ea013404786b10ce2042c1768b50811f044c08a804d27ea2a6c0fb805a809b013408a811300b60034047404d8d6219c408582ed16aa1574277847b004a1ac4340942924c60134042c275098901360a187a506ce0c048319581074100969fa9263004a021408e8109009a045456e8ae5021e043456f410fa4c60424042804d022a044c10189c2809b042407c9263009a2b6a084c11d01f200949fa926303fe043c0848d52821f07fc0fb811d010a00949fa9263022628740878a1e823b03e4042942924c6356408a811315c207dc510411b88ca0a1a07cc6b10cde042c257400f8c5219fc2328305001e48a2042c0250d6219c408582ed0d6a1814340866f28524fd49318ca3194a18a4042842527e22d5464d8c5728310216085804d010902ae068820316a90096358867102160bb49318ca90cfe4fd46b5866f01562ba408a83631ac210949f88d7f004a073407c925081571ac4338810b05da498c654866f095e07dc0558d60821f)))) (q (q (ReplayFast.packedGroup 6 0x53427b8fe4802b0054000802902fe01340cc867f08fe00740248165006e007c060403d803a012400a81151702056c08f8467007a0412026c1a3002a00a40bf801d016611b40bd80c3009a0174033401582f6014c014801501320184033c01d0092048c0af80ef0261014e014805280c300a400a805d00a719fc0a6806b00a5017609c80990d6e1e14409801d009204ec07c88fb0181014e00e804902aa04440828b54808302cc04d4029803a1934017401d803a052406c802901fe0104170806100ed0106020847b00a604ec277816b10c20512020c2e100820072014c1390002014c02e83390cfe00a4060405d8cfe025400080c10c4e420406f4053803a0b8403e404f89ea024c2b9402981ba050ca5b8108803b007407d80d9018200a433e81390c4e014c02e804f02fa29bc40995930225013e01481390cfa0304030815714de204c0279407000200da027c05d018200a409c86270cfa055c53788132b261ae49fd87cd0fb60d9c03393bb02f20af412e87110ca2023c593804f0c0a1684087869f017d019e07586b90052055c033871d01e2248c081405d80a60304014867d0d72054c0868061026e2e441d3847b0f2a0602029c0c1005204e4313867d0d720ce40be8a6f00ce4fec40987550f9a023409e802901820ce40be8a6f1026189c1b594070e3602d436586630d1a10342a985710322069c0cf80f88053000401482e100a6020401482e100ba321c030803701821ae407882e102de19fc313807b05620c740a7815d009e2c3c41f825d03425afa03dc0c10c4e1ae4030814b17224fec587883f0f9a0684590807a810300a404080df033205cc18e867f026e4d740604081832e00a607380ff010203c41ae80c10d7200a407681ab027d00a600a81f9005102060738b8f0282054c168812905d6487404081a081cf039c19c838b02e605e415e8ef508d504f6000813c804f009c3644161a676086c1e686090811044e000811281a301245c7408181e202041ae80e6810319f406086b90f0a200440987c7003a0344000808081a311f433e85410322103c05a8b2127a90186030801503f200ba030c00100c2319c06086b9009200bc06c806105c2026433f820301a10186075800701d601840ab8179057a023e0ca82d1018205ac0ba863b1dfa20048e187c71aea04e2030c0eb05a20c3c0b08248809349d40248061005d012693a804900e204b40434049a4ea00bc0249275040605ec04783bf000e06ca0c0cb8f03024a0a0d5ce011002470c06088c30221040e081810c829b2d540a680ec82c31ff40b041a383ee00ba0a4c00701d5048627b8c06810304840a4814b2b26053a03dc61b0b46065430e840d034201ec0d481a10cee0d3c1a582a5033e005438881a30c82210a03dc07b081a187203dc1a1035501e604081ff000e01ec0da8079028906d6294800e810302040d641498292189c09041b382721adc07d80f101d63d0c0a24091812201ea0d7c0b3095d060e304809482cb059408d85550239034607d818302f603420d6c203005d00362a5800c8357153400641a98a9e00320d3c5510019068e2bb800c83430684006419f89160032070c00101c103960729558815f1724057414d88ca0532026c67f009a3bba081c31d020501965b38b7700ca2db20cdc5270151066616582c90225065e089831d02a503562ab876e807b00f406a404d807a013203cc03d00f100de01e8036832b00f45f34073807a01ca0c1c03d06f9060601e8dd482ff00f41a24099807a02620bec03d0509055e01e815682f700f46e34179807a1c2a0bac03d03a105ce01e8c8a82df00f48e6416b807a346a0b2c03d2d99058601e88fc82bf00f474f415d807a35a20adc03d1b4d056601e8e8e82ab00f467b4153807a36620a7c03d1a9d053601e8cd8829700f46e24149807a39120a2c03d154d050e01e8abc828300f4664413f807a329a09ec03d1a7904ee01e8bde827300f45fa4137807a3102098c03d1da104a601e8e08824700f47734121807a392208fc03d1b6d047601e8ea2823700f476a4115807a36d2089c03d1a61044601e8d20821f00f460f410d807a2c12084c03d15e903fe01e8b8881fb00f459440fb807a2eaa07cc03d179103c601e8b4281d700f45ae40e7807a2e7206fc03d16e9037601e8ae681b300f45dd40d187825352060c03d17d901ae01e8d2100d603b2059c485001900f6000803c81371524006401f8d6e02cc983801e811f146c9c9408b8a5212fc38380e5013501fe00382d124ae0364737406f80b62db41918b94807b022c03786a5010e03f434180a9007a1ab43fb80dd040e0254911846700fd022e352806f010e0104268407f84060302020c203015100360208b93000e003403ec1f7015101ee00380a8808301045eb800d01160c8c08c805b1762496433e807a808301045a9407b96722dfca5b8bd080d7189c5ac4041863a022a006c08b00820c745c9800100d600345ea406b80fe01060208b52801b01ac007800d0a52148c28e8bd70f52023a035c00f001a14a4291851d17ae023c03e800d17ae037c035800f0a52148c28e807b011f1adc02080df1596275466f80f119d900365e680e724be023c06895e31d062f5c0068eb081a32f5c0738bcd24be578c5df80d1179d023e92f80911c96578c72e808f1cb1039e02d80410025) (ReplayFast.packedGroup 6 0x3fe45a3401180062e4464f8cf517860db43048046801f005434b860f12ee01240cd800316aa11b40528b5109ee3c1418d8703037a01a45ac4007819a2d9a001c0050152005400f8019002e19fc92f81b500062f045e18a9b17960d8c008809480070054003801f001e13b40158029176a2ef4001809480530054015801f0032005c00784ed005a505cad1802915522a840318094805b0054015800f09da02543c987b502ed009e3ce91c30aba009a015c015005a1a5400381b5003e003c2768bd900562ecc5f083cd08f612743c891c30f3a131c17d958f012900b600a81b5020e0054016801f0032005c00784ed000e00045b38b7716de2a44019855d079a3654ad1402d802a497c051402b80f2006400b8007108100a603c8017000e02542338840804718cc04a401983ee008200bc015000a00640da8b55169a11840118007169e005c5a8800f09da578c04a816116ad008e00280071cb5008600280a8803300140254017802a001400980a08017060c5ab40098ee60102003c0910029001600080150012010c00c800702d201bc01480090092002c2838005002e0084085939f0046067c00685530b1e1e943da86612ae100a65cf8323005900860a38169000e00141c5801705da05b416a8956801702b40104009805200240eb800a803f578c00a400b8012059c9b98ec4801300540038017003200ac02d8009001603840a3818905e2144cabf927f016e032c1558475012a00c400f803526d637fa01ad12d22aa192c8a740319f0a3dc43258f7e803f0ffc1f383f922c217a48ab400b8056016c0048007003213b405380b7018e0834092887d1995002600a80190056016c04f80170012002c01e8034801700540048017000e00ac02d809f006e417c0059257204a00c417682d505a619dc17882ff003e2e445d78b7d06a600ec06a87a50aa6158c2b080388077005c81284ed0932063c39b9070803f005400b80070056016c04f803720be00240059257204a007c018c05b173e2ddc5c58bcb177a0bfc277847b20ee0634795803b010a0d4c2af855b00620e740c28763051e1eec8e9805e801700540048037002e00ac02d809f000e0064092818910e2002c0fa9079007e0f545e5403f802a027c2ae8503175d002600a8037002e417c015805b013e001c00c8bc1172a2db45d982f700120624278800a8013005400c8bc100b6027c5d9847b17c21f4c00b8ef320be495c176902505e22e0433b86710cea0b4c16a8353007e154c36081f50cae419c00485d517b100fe00a8b8100b6027c5d98be1178241e401f856d0ad600e6006809b03221be40e0877100da3f6c838829702a21264795818d20ed00de00c8017009a00e402680370056016c0038017003205c417e818d1eaa0624438800505e20bb44c0867705aa3fe437c803f034e04048fe90e107ce1daa026c037002a0064015805b013e00f4003887103ea3fe425d8baf0a062f0201ecb6916da13bc5b340378056016c0928ccb006e13b443e40378032005c01b8039806a2db201bc019002e00ac02d8125006e03cc3a7867703620b840b882fd031a3d5401c81c1007a027401f90e8807300e408b8fee806f005404f8037206900d65b4941316ed00ae0b4896d002e00640038169026a05b410581330a5900a600380348033005c00a800700020064a4f80290a522664a0d86710d2e00140a3838b0b8604bc02c82ed0056002c7c283fd22a900ae01580af17d1011603a8f2f1eb20bf45b44035800a0e2a014c0ab0033005402680012402001c1c58147293e00642918029012e04d402d40198002001c9008045002a01340038147000248041c5949f00a600d4085801905d619dc338805b037e070c2cc800d0716013c11782bd1ca1013e59b8b45166a013c596403585de0b540b1816d00b5006602680070002480412280d300322594028822b00b60e2cb38826b1ca200d2029c2b7002901360ce8014807f00fc16c8bc0807f15542b38be0807b06a4006845303e9005e04b8005802a19ac0029677002a19ac0028ef10099001600a80530cd6000492b8005009a00f400b818b0d69005e00a804d013e495c085803f0cd6001c000801700ae01740308037211e0fb484c4061a2020fb487d405da4ae042c33580070002005c7b180371e71015e00a804d013e495c08580070002005c02b805d07d63d7401b8f3280bb495c085803f000e000400b8f59006e3cba02bc015009a027c92b810b007e001c000801707e6101487a9089006f0bf401b404d809a035a002c0150cd60012029c015009a19ac168800700020bac92b805708da0acca0d82450f86092c41e404da4b20004162807e807f00543359515002a0b44175925700ae19ac0038001002e1ff4026869707ba032c01f404d876e0694123863d019220942d7403da53a495a01bc00116ee2da45b6926116cd00be30780148053240c25084ae804b00543598697004900768f98015803a0054043401f8d1a13dc3eb401d803e046400e401f803a01240008037002a01c4924812d01ee04e407f8073003e02cc0d78ec309da1f5c09d401f803a012407c8733028900560d68029003a0124000804d007a00540aa8159023a057433f83550161005601e804d002a046c09184670242064c01781f701f9005601e801d009201340b28001006e00a400a8b55027e)) (q (ReplayFast.packedGroup 5 0xee00180bc8073000c07040159332005201bd3f5002900d629480148063148400a402d8d6a0052015c697002900a60018b90804f000c5c7402380062e3200fc003057900660018b30801f149c00a400b8006005401080050016506c01380bc8017000c007800501ea006400380010042007c005831d00060054002800f0032001c01380bd097e00842a989990d2e181407a800116de008c0448b708047000c00a8021001e001400c80070046000400f812b0a4e009c05e9215009212fc0458457004a266434b8b6f079a42240728f950dda2a44014810b01ea00ac89b83992096033c0e496b7102500ae00a80030042003c0028019000e000401380bd009212fc0458457004a266434b8b6f079a21d407a873d230e18a404a4029800600040709095230243f41e682fd16dd009e00a8003000a003c00c8007009200940008021003e149c07a858909ee1574062919f073244f40ed80ba804b00040414023935e005200fc0150a4e01240938669091203941e84019802a008492f8003002a003c00c8005063a2d7c1b6802100022d4427880c5017a14a44cc869716ae00940114019800a00045a3801500060064278800501ea12dc00780210002007c29495e3004a2dbc011c3cd2301007e1ad84970002019200cc00f06b6008400180150cfa000400280f516d21adcb3b860500462dc2003c001000d003e0018015003e00840078527171e14845c8847b09da00140138019005203d200cc003000234ec00c8e068053000c000801900c634e2013c0150006008400780050a5202f2007c0152852003a012c00328aa50b41ee91a3233e0854223400f8006003c0008005172e2d8c07a809501c218a487e91a305fa0be484a915f03c64c02007c01500060084002800f0d2e266405e84f70a0603445c8400f802a000c002800f0092527c5c785030179003e0018005172213dc2788b8f001e009c05e80150006008400084bf059a1c1c5b19373004a4222013c003002a2e442788b8f09ee008400083f1079a12f46f889990e0e19bc20a84af030e3cca012c00300020bf417d90f522ae0aa406d4019804e15743494009819202e4065844d0011005e35780148023000c00280f4801f012458d86d88017002c5aa8049001e02945a8826d0209002e00a800f0092148c054801701ca002c074845b08e2022c2df802480170124a168553015209b400a80e51ffa148c024800b077200648c68faf07da004200cc00b077200647ce83e90023004491483cd1a25006620192290129005e00a85230b3e263400b84e30081005e00a8ffd0092148c0f884190b3e000c22f8377237a004410a82590ace) (q (ReplayFast.packedGroup 3 0x2400280a9000600c400d83cd0066001400480a90062006c0078007007613b401183c11bc21574008400b801200d401040098016007401b89970002004400280a90036000c1e68025005a00543378027003e02a40fc80190036004c00684f1000e12bc25681f1082a263440780550012405413d85c321a900262b3800908e1003601c90f722720a248c4856b0ace15b400680e32862404c0a8827b008a1b4486940278b36002a012c01b00060f344cb803b09ee1574239918880170014000800b012a118c011c023169a0c745b24007800e009a00cc00100322cac18e8b2c803b00bc00e401b804a00a2001c0030035) (ReplayFast.packedGroup 0 0x80030056005c01780038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34048 : (runProg 6 (evenMask 217) (s34048,get4 s34048 0) p34048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h94 h100 h114 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have good : Claims4 f s34048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z6983,(R u1 Z4 1)⟩,⟨(R u80 Z801 80),(R (R Z4781 u86 86) u120 120),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u36 Z1835 36),(R Z5200 u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2664,(R Z5648 u117 117),Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4140 u20 20) u84 84),Z7267,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u54 54),(R (R Z4898 u117 117) u120 120),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2102 57),(R Z5296 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,(R Z5792 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4311 u127 127),Z7625,(R u65 Z427 65)⟩,⟨Z1358,(R Z4987 u117 117),Z1358,Z1358⟩,⟨Z2252,(R Z5394 u120 120),Z2252,Z2252⟩,⟨Z3425,Z6587,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z577 80),(R Z4635 u117 117),Z7823,(R u80 Z577 80)⟩,⟨Z1584,(R (R Z5108 u20 20) u84 84),Z1584,Z1584⟩,⟨(R Z2450 u127 127),(R Z5499 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3670,Z6852,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3980 u20 20) u84 84),Z7036,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4808,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R (R Z5221 u86 86) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2745,(R (R Z5724 u102 102) u127 127),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7289,(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z4916 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z5320,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3060 121),(R (R Z5815 u120 120) u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,(R Z4418 u127 127),Z7679,Z473⟩,⟨(R u28 Z1398 28),(R Z5047 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2278,(R Z5417 u127 127),Z2278,Z2278⟩,⟨Z3493,Z6741,Z3493,Z3493⟩⟩,⟨⟨Z635,(R Z4670 u127 127),Z7844,Z635⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5138 u20 20) u84 84) u102 102),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2507,(R Z5550 u127 127),Z2507,Z2507⟩,⟨Z3719,Z6872,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,Z7147,(R u1 Z40 1)⟩,⟨Z917,(R Z4851 u102 102),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5245 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5748 u102 102) u117 117),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4223 u86 86),Z7510,(R u71 Z327 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z4937,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2207,Z5345,Z2207,Z2207⟩,⟨Z3228,(R Z5837 u127 127),Z3228,Z3228⟩⟩,⟨⟨Z492,(R Z4528 u102 102),Z7725,Z492⟩,⟨Z1472,(R (R (R (R Z5070 u20 20) u84 84) u86 86) u120 120),Z1472,Z1472⟩,⟨(R Z2320 u46 46),(R Z5454 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3550,Z6794,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z680 80),Z4735,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u36 Z1723 36),(R (R Z5158 u20 20) u84 84),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u118 (R u114 Z2599 114) 118),(R Z5603 u102 102),(R u118 (R u114 Z2599 114) 118),(R u118 (R u114 Z2599 114) 118)⟩,⟨Z3784,Z6890,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,Z7221,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z4871,Z1038,Z1038⟩,⟨(R u36 Z2041 36),(R Z5275 u86 86),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2940 57),(R Z5767 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4271 u102 102),Z7597,(R u71 Z363 71)⟩,⟨Z1288,Z4961,Z1288,Z1288⟩,⟨Z2236,Z5375,Z2236,Z2236⟩,⟨Z3353,(R (R Z5869 u117 117) u120 120),Z3353,Z3353⟩⟩,⟨⟨Z541,Z4582,Z7789,Z541⟩,⟨(R u62 Z1518 62),(R (R Z5088 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2409,(R Z5472 u127 127),Z2409,Z2409⟩,⟨Z3615,Z6815,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4759 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1819 36),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2643,Z5623,Z2643,Z2643⟩,⟨Z3830,Z6912,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,Z7005,(R u1 Z12 1)⟩,⟨(R u80 Z806 80),Z4790,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u36 Z1839 36),(R (R Z5205 u86 86) u120 120),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2672 36),(R Z5652 u127 127),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4151 u20 20) u84 84),Z7273,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4902 u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5306 u86 86) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z5797,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4342,Z7634,Z436⟩,⟨Z1384,(R (R Z5008 u102 102) u117 117),Z1384,Z1384⟩,⟨(R u36 Z2256 36),(R Z5399 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3433,Z6713,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z585 80),Z4642,Z7827,(R u80 Z585 80)⟩,⟨Z1600,(R (R Z5113 u20 20) u84 84),Z1600,Z1600⟩,⟨Z2454,(R Z5506 u120 120),Z2454,Z2454⟩,⟨Z3675,Z6857,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3994,Z7048,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4812 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z5230 u86 86),Z1937,Z1937⟩,⟨Z2830,(R (R Z5729 u102 102) u120 120),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7367,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z5326 u127 127),Z2171,Z2171⟩,⟨(R u28 Z3081 28),(R Z5820 u120 120),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z480,Z4440,Z7685,Z480⟩,⟨(R u28 Z1406 28),(R Z5056 u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2287,Z5424,Z2287,Z2287⟩,⟨Z3501,Z6752,Z3501,Z3501⟩⟩,⟨⟨Z647,(R (R Z4712 u117 117) u120 120),Z7848,Z647⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5145 u20 20) u84 84) u102 102) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5558 u127 127),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3737,Z6877,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4051 u20 20) u84 84),Z7158,(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z4856 u102 102) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5260 u86 86) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,(R (R Z5752 u102 102) u127 127),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4239 u86 86) u117 117),Z7518,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z4942,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z5350,Z2214,Z2214⟩,⟨(R Z3234 u64 64),(R Z5846 u127 127),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z503,(R (R Z4542 u102 102) u120 120),Z7731,Z503⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5074 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5459 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3583,Z6800,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z716 7),Z4742,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5163 u20 20) u84 84),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2613,Z5608,Z2613,Z2613⟩,⟨Z3803,Z6895,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7227,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z4875 u127 127),Z1060,Z1060⟩,⟨(R u36 Z2049 36),(R (R Z5281 u86 86) u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2946 57),(R Z5773 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4282,Z7602,(R u71 Z367 71)⟩,⟨Z1322,(R Z4965 u127 127),Z1322,Z1322⟩,⟨Z2240,Z5380,Z2240,Z2240⟩,⟨Z3376,Z6029,Z3376,Z3376⟩⟩,⟨⟨Z546,Z4594,Z7800,Z546⟩,⟨Z1554,(R (R Z5093 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2415,Z5479,Z2415,Z2415⟩,⟨Z3641,Z6821,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z785 80),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u36 Z1823 36),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2649,(R Z5628 u117 117),Z2649,Z2649⟩,⟨Z3837,Z6954,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,Z7017,(R u1 Z16 1)⟩,⟨(R u80 Z810 80),Z4797,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1885,(R Z5209 u86 86),Z1885,Z1885⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5713 u102 102) u117 117),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4160 u20 20) u84 84),Z7278,Z267⟩,⟨(R u7 Z1143 7),(R (R Z4906 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5310 u86 86) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z5801 u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4372,Z7641,Z453⟩,⟨(R Z1388 u92 92),(R Z5018 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2260 36),(R Z5408 u117 117),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3447,Z6723,Z3447,Z3447⟩⟩,⟨⟨Z599,Z4654,Z7833,Z599⟩,⟨(R Z1604 u127 127),(R (R Z5118 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5512,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3707,Z6861,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,Z7067,(R u65 Z32 65)⟩,⟨Z859,Z4828,Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5234 u86 86) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2843,(R (R Z5734 u102 102) u117 117),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u86 86),Z7392,(R u71 Z318 71)⟩,⟨Z1197,(R Z4924 u86 86),Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z5335,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5829 u120 120),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z484,(R Z4455 u117 117),Z7703,Z484⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R (R Z5060 u20 20) u84 84) u86 86),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2293 u100 100),Z5429,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3519,Z6758,Z3519,Z3519⟩⟩,⟨⟨Z652,(R (R Z4719 u117 117) u127 127),Z652,Z652⟩,⟨(R u65 Z1695 65),(R (R Z5149 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5582 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z6881,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4070,Z7176,(R u65 Z66 65)⟩,⟨Z961,Z4860,Z961,Z961⟩,⟨(R u71 Z2016 71),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5757 u117 117),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4250 u86 86) u127 127),Z7547,(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z4948 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R Z5366 u102 102),Z2221,Z2221⟩,⟨Z3322,(R Z5850 u120 120),Z3322,Z3322⟩⟩,⟨⟨Z518,(R (R Z4551 u102 102) u127 127),Z7772,Z518⟩,⟨(R Z1499 u125 125),(R (R Z5079 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z5463 u102 102) u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3591,Z6805,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4750 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1803,Z1803⟩,⟨Z2623,(R Z5613 u117 117),Z2623,Z2623⟩,⟨Z3822,Z6899,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4130 u20 20) u84 84),Z7257,(R Z162 u20 20)⟩,⟨(R (R Z1074 u86 86) u117 117),Z4881,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5287 u86 86),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2957 121),(R Z5782 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4294,Z7608,Z387⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4975 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2244 36),Z5385,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3385,Z6083,Z3385,Z3385⟩⟩,⟨⟨Z555,(R Z4610 u120 120),Z7806,Z555⟩,⟨Z1566,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2426,(R Z5484 u117 117),Z2426,Z2426⟩,⟨Z3647,Z6830,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z791 80),(R Z4768 u86 86),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u36 Z1827 36),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2656,Z5633,Z2656,Z2656⟩,⟨Z3859,Z6963,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7028,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4802 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u102 102),(R Z5215 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2740 u54 54),(R Z5718 u102 102),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4172 u20 20) u84 84),Z7285,(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z5314,Z2151,Z2151⟩,⟨(R u121 Z3047 121),(R (R Z5811 u117 117) u120 120),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z462,(R Z4407 u117 117),Z7662,Z462⟩,⟨(R Z1392 u92 92),Z5024,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2271,(R Z5413 u117 117),Z2271,Z2271⟩,⟨Z3455,Z6728,Z3455,Z3455⟩⟩,⟨⟨Z625,Z4665,Z7838,Z625⟩,⟨(R u28 Z1611 28),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u80 Z2487 80),Z5519,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3713,Z6866,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,Z7113,(R u1 Z36 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z4836,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u7 Z1986 7),(R Z5240 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2851,(R (R Z5743 u102 102) u117 117),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4210 u86 86) u102 102),Z7503,(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R (R Z4933 u86 86) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2194,(R Z5339 u127 127),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5833 u117 117),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z488,(R Z4466 u127 127),Z7714,Z488⟩,⟨Z1447,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1447,Z1447⟩,⟨Z2313,Z5438,Z2313,Z2313⟩,⟨Z3534,Z6762,Z3534,Z3534⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4730 u127 127),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u65 Z1703 65),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u118 (R u114 Z2592 114) 118),(R Z5598 u102 102),(R u118 (R u114 Z2592 114) 118),(R u118 (R u114 Z2592 114) 118)⟩,⟨Z3761,Z6885,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,Z7204,(R u65 Z70 65)⟩,⟨(R Z968 u84 84),Z4866,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5270 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z5763,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4258,Z7558,(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z4953,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R Z5371 u102 102),Z2225,Z2225⟩,⟨Z3337,(R (R Z5865 u117 117) u127 127),Z3337,Z3337⟩⟩,⟨⟨Z525,Z4562,Z7778,Z525⟩,⟨(R u62 Z1510 62),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2405,Z5468,Z2405,Z2405⟩,⟨Z3610,Z6811,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4754 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1814 u100 100),(R (R Z5173 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2634,Z5617,Z2634,Z2634⟩,⟨Z3826,Z6906,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4135 u20 20) u84 84),Z7262,(R (R Z191 u84 84) u100 100)⟩,⟨Z1082,(R Z4886 u120 120),Z1082,Z1082⟩,⟨Z2083,(R (R Z5291 u86 86) u127 127),Z2083,Z2083⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5786 u120 120),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4304 u120 120),Z7615,(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R Z4980 u102 102),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,(R Z5389 u127 127),Z2248,Z2248⟩,⟨Z3412,Z6515,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z566 28),(R Z4619 u127 127),Z7811,(R u28 Z566 28)⟩,⟨Z1579,(R (R Z5102 u20 20) u84 84),Z1579,Z1579⟩,⟨Z2438,(R Z5490 u117 117),Z2438,Z2438⟩,⟨Z3656,Z6836,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z797 80),(R Z4775 u86 86),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1831 36),(R Z5194 u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2660,(R Z5637 u127 127),Z2660,Z2660⟩,⟨Z3863,Z6976,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,Z6987,(R u1 Z5 1)⟩,⟨(R u80 Z803 80),(R Z4782 u86 86),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u36 Z1836 36),(R Z5201 u86 86),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,(R (R Z5649 u117 117) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4146 u20 20) u84 84) u102 102),Z7268,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),(R Z4899 u117 117),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2112 121),(R (R Z5297 u86 86) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),(R Z5793 u120 120),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4318,Z7627,(R u65 Z428 65)⟩,⟨Z1378,(R Z4988 u120 120),Z1378,Z1378⟩,⟨(R u36 Z2253 36),Z5395,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3427,Z6611,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z579 80),(R Z4636 u117 117),Z7824,(R u80 Z579 80)⟩,⟨Z1585,(R (R Z5110 u20 20) u84 84),Z1585,Z1585⟩,⟨(R Z2451 u127 127),(R Z5502 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3671,Z6854,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3986,Z7040,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4809 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5222 u86 86),Z1925,Z1925⟩,⟨Z2825,(R Z5725 u102 102),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4182 u20 20) u84 84),Z7291,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z5322,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3069 u127 127),(R Z5816 u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z476,(R Z4428 u102 102),Z7680,Z476⟩,⟨(R u28 Z1400 28),(R (R Z5051 u117 117) u120 120),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2280,Z5418,Z2280,Z2280⟩,⟨Z3496,Z6743,Z3496,Z3496⟩⟩,⟨⟨Z641,(R Z4672 u127 127),Z7845,Z641⟩,⟨Z1659,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5551,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,Z6874,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,Z7153,(R u1 Z41 1)⟩,⟨Z935,(R Z4852 u102 102),Z935,Z935⟩,⟨(R u7 Z1995 7),(R (R Z5246 u86 86) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4224 u86 86),Z7513,(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4938,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,Z5347,Z2210,Z2210⟩,⟨Z3231,(R Z5843 u117 117),Z3231,Z3231⟩⟩,⟨⟨Z493,(R (R Z4538 u102 102) u117 117),Z7726,Z493⟩,⟨Z1484,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1484,Z1484⟩,⟨Z2321,(R Z5455 u102 102),Z2321,Z2321⟩,⟨Z3566,Z6795,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z689 80),Z4736,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1737 u50 50),(R (R Z5160 u20 20) u84 84),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u114 Z2602 114),(R (R Z5605 u102 102) u120 120),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3787,Z6892,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,Z7223,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z4872 u117 117),Z1044,Z1044⟩,⟨(R u36 Z2042 36),(R (R Z5276 u86 86) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2941 57),(R Z5770 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4272 u102 102),Z7598,(R u71 Z364 71)⟩,⟨(R u28 Z1300 28),(R Z4962 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2237,Z5377,Z2237,Z2237⟩,⟨Z3355,(R (R (R Z5870 u117 117) u120 120) u127 127),Z3355,Z3355⟩⟩,⟨⟨Z543,Z4584,Z7792,Z543⟩,⟨(R u62 Z1519 62),(R (R Z5089 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2411,Z5473,Z2411,Z2411⟩,⟨Z3618,Z6816,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4760 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1820 36),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2645,(R Z5624 u127 127),Z2645,Z2645⟩,⟨Z3831,Z6914,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,Z7007,(R u1 Z13 1)⟩,⟨(R u80 Z807 80),Z4792,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u36 Z1842 36),(R Z5206 u86 86),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u36 Z2674 36),(R Z5709 u102 102),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4152 u20 20) u84 84),Z7274,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4903 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z5798 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4350,Z7635,Z440⟩,⟨Z1385,(R Z5010 u102 102),Z1385,Z1385⟩,⟨(R u36 Z2257 36),(R Z5400 u120 120),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3443,Z6717,Z3443,Z3443⟩⟩,⟨⟨Z587,Z4644,Z7828,Z587⟩,⟨(R Z1601 u127 127),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2459,(R (R Z5507 u120 120) u127 127),Z2459,Z2459⟩,⟨Z3677,Z6858,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,Z7049,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4813,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5231 u86 86) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2836,(R Z5730 u102 102),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7374,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z4921 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5327,Z2177,Z2177⟩,⟨(R u28 Z3091 28),Z5821,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z481,Z4441,Z7686,Z481⟩,⟨(R u28 Z1407 28),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2289 u100 100),Z5426,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3503,Z6755,Z3503,Z3503⟩⟩,⟨⟨Z649,(R Z4713 u117 117),Z7851,Z649⟩,⟨(R u65 Z1689 65),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5565 u127 127),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3738,Z6878,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4052 u20 20) u84 84),Z7164,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z4857 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2010 71),(R (R Z5261 u86 86) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z5753,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4242 u86 86) u120 120),Z7520,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z4944,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z5351 u127 127),Z2217,Z2217⟩,⟨(R Z3235 u64 64),(R (R Z5847 u117 117) u120 120),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4543 u102 102) u120 120),Z7732,Z514⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5075 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5460 u102 102) u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3585,Z6801,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z719 7),Z4746,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1765,Z1765⟩,⟨Z2614,Z5609,Z2614,Z2614⟩,⟨Z3805,Z6896,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4126 u20 20) u84 84),Z7241,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u86 86),Z4876,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2054,(R Z5283 u86 86),Z2054,Z2054⟩,⟨(R u57 Z2948 57),(R Z5779 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4284,Z7604,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4966,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2241,(R Z5381 u127 127),Z2241,Z2241⟩,⟨Z3378,Z6031,Z3378,Z3378⟩⟩,⟨⟨Z548,Z4596,Z7801,Z548⟩,⟨Z1557,(R (R Z5094 u20 20) u84 84),Z1557,Z1557⟩,⟨Z2418,(R Z5480 u127 127),Z2418,Z2418⟩,⟨Z3642,Z6822,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4765 u20 20) u84 84) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u36 Z1824 36),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2651,(R Z5629 u120 120),Z2651,Z2651⟩,⟨Z3840,Z6955,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7018,(R u1 Z17 1)⟩,⟨Z811,(R Z4798 u127 127),Z811,Z811⟩,⟨Z1893,(R (R Z5211 u86 86) u102 102),Z1893,Z1893⟩,⟨Z2731,(R Z5715 u102 102),Z2731,Z2731⟩⟩,⟨⟨Z268,(R (R Z4162 u20 20) u84 84),Z7279,Z268⟩,⟨(R u7 Z1145 7),(R (R Z4907 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z5311 u86 86) u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z5807 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4386,Z7656,Z456⟩,⟨(R Z1389 u92 92),Z5019,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2261,(R Z5409 u120 120),Z2261,Z2261⟩,⟨Z3449,Z6724,Z3449,Z3449⟩⟩,⟨⟨Z609,(R Z4658 u117 117),Z7834,Z609⟩,⟨(R Z1605 u127 127),(R (R Z5119 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5514,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3708,Z6862,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4016,Z7084,(R u65 Z33 65)⟩,⟨Z864,Z4829,Z864,Z864⟩,⟨Z1977,(R (R Z5236 u86 86) u102 102),Z1977,Z1977⟩,⟨Z2848,(R (R Z5735 u102 102) u120 120),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4200 u86 86),Z7393,(R u71 Z319 71)⟩,⟨Z1198,(R Z4927 u86 86),Z1198,Z1198⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5336 u117 117),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3121 u92 92) u122 122),Z5830,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z485,(R Z4456 u117 117),Z7705,Z485⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R (R Z5062 u20 20) u84 84) u86 86) u102 102),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R Z2294 u100 100),Z5433,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3521,Z6759,Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R Z4720 u117 117) u127 127),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5150 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u118 (R u114 Z2587 114) 118),(R (R Z5583 u117 117) u127 127),(R u118 (R u114 Z2587 114) 118),(R u118 (R u114 Z2587 114) 118)⟩,⟨Z3758,Z6882,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,Z7179,(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4863,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5266 u86 86) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5758 u120 120),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4251 u86 86) u127 127),Z7548,(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z4949 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R Z5368 u102 102),Z2222,Z2222⟩,⟨Z3323,(R (R Z5851 u120 120) u127 127),Z3323,Z3323⟩⟩,⟨⟨Z519,(R (R Z4552 u102 102) u127 127),Z7774,Z519⟩,⟨(R u62 Z1504 62),(R (R Z5080 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z5464,Z2401,Z2401⟩,⟨Z3593,Z6806,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1805,Z1805⟩,⟨Z2625,(R Z5614 u120 120),Z2625,Z2625⟩,⟨Z3823,Z6900,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4131 u20 20) u84 84),Z7258,(R Z188 u84 84)⟩,⟨Z1077,(R Z4882 u127 127),Z1077,Z1077⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5288 u86 86) u117 117),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2961 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4299 u117 117),Z7609,(R u1 Z389 1)⟩,⟨Z1341,(R Z4976 u120 120),Z1341,Z1341⟩,⟨Z2245,(R Z5386 u117 117),Z2245,Z2245⟩,⟨Z3386,Z6197,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z556 28),Z4614,Z7808,(R u28 Z556 28)⟩,⟨Z1574,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1574,Z1574⟩,⟨Z2427,(R Z5485 u120 120),Z2427,Z2427⟩,⟨Z3649,Z6832,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z794 80),(R Z4771 u86 86),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1828 36),(R (R (R (R Z5191 u20 20) u84 84) u120 120) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2657,(R Z5634 u117 117),Z2657,Z2657⟩,⟨Z3860,Z6966,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,Z7029,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4803,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5218 u86 86) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2741 u54 54),(R (R Z5721 u102 102) u117 117),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7286,(R (R Z298 u86 86) u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z4912 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),(R Z5316 u102 102),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3048 121),(R Z5812 u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z469,(R Z4408 u117 117),Z7665,Z469⟩,⟨Z1393,(R Z5025 u117 117),Z1393,Z1393⟩,⟨Z2272,(R (R Z5414 u117 117) u127 127),Z2272,Z2272⟩,⟨Z3456,Z6731,Z3456,Z3456⟩⟩,⟨⟨Z628,Z4666,Z7839,Z628⟩,⟨(R u28 Z1617 28),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u80 Z2489 80),(R Z5533 u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3715,Z6867,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,Z7117,(R u1 Z37 1)⟩,⟨(R u114 Z899 114),(R Z4837 u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1987 7),(R Z5242 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5744 u102 102) u120 120),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4211 u86 86) u102 102),Z7504,(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z4934 u86 86) u120 120),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2196,(R Z5341 u102 102),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5834 u117 117) u127 127),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z489,(R Z4522 u102 102),Z7715,Z489⟩,⟨Z1461,(R (R (R Z5066 u20 20) u84 84) u86 86),Z1461,Z1461⟩,⟨(R Z2316 u46 46),(R Z5440 u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,Z6763,Z3545,Z3545⟩⟩,⟨⟨(R Z677 u46 46),(R Z4732 u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1704 65),(R (R Z5155 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u118 (R u114 Z2593 114) 118),(R Z5599 u102 102),(R u118 (R u114 Z2593 114) 118),(R u118 (R u114 Z2593 114) 118)⟩,⟨Z3762,Z6887,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,Z7210,(R u65 Z71 65)⟩,⟨Z969,(R Z4867 u127 127),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5272 u86 86),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R Z5764 u117 117),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4260,Z7565,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z4956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R (R Z5372 u102 102) u127 127),Z2226,Z2226⟩,⟨Z3341,(R Z5866 u120 120),Z3341,Z3341⟩⟩,⟨⟨Z529,Z4564,Z7780,Z529⟩,⟨(R u62 Z1513 62),(R (R (R Z5085 u20 20) u84 84) u120 120),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2406,(R Z5469 u117 117),Z2406,Z2406⟩,⟨Z3611,Z6812,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4755 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2635,Z5618,Z2635,Z2635⟩,⟨Z3827,Z6908,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4136 u20 20) u84 84),Z7264,(R (R Z192 u84 84) u100 100)⟩,⟨Z1088,Z4887,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5293 u86 86),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5787 u120 120) u127 127),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,Z7616,(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),Z4981,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,Z5390,Z2249,Z2249⟩,⟨Z3413,Z6519,Z3413,Z3413⟩⟩,⟨⟨(R Z568 u16 16),(R Z4620 u127 127),Z7813,(R Z568 u16 16)⟩,⟨Z1580,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1580,Z1580⟩,⟨Z2440,(R Z5491 u120 120),Z2440,Z2440⟩,⟨Z3658,Z6848,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z798 80),(R Z4776 u86 86),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1832 36),(R Z5195 u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2661,(R Z5643 u117 117),Z2661,Z2661⟩,⟨Z3864,Z6977,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z6988,(R u1 Z6 1)⟩,⟨(R u80 Z804 80),(R (R Z4783 u86 86) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1837 36),(R Z5203 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2666,(R Z5650 u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4147 u20 20) u84 84) u102 102),Z7269,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z4900 u117 117) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z5303 u86 86) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z5794,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4330,Z7628,(R u65 Z430 65)⟩,⟨Z1379,Z4989,Z1379,Z1379⟩,⟨Z2254,(R Z5396 u127 127),Z2254,Z2254⟩,⟨Z3428,Z6673,Z3428,Z3428⟩⟩,⟨⟨Z581,(R Z4638 u120 120),Z7825,Z581⟩,⟨Z1590,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1590,Z1590⟩,⟨(R Z2452 u127 127),(R (R Z5503 u117 117) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3672,Z6855,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3988,Z7044,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4810 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z5224 u86 86) u102 102),Z1928,Z1928⟩,⟨Z2826,(R Z5727 u102 102),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4183 u20 20) u84 84),Z7292,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5324 u120 120),Z2164,Z2164⟩,⟨Z3071,Z5818,Z3071,Z3071⟩⟩,⟨⟨Z478,Z4430,Z7681,Z478⟩,⟨(R u28 Z1401 28),(R Z5052 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2281,Z5421,Z2281,Z2281⟩,⟨Z3498,Z6744,Z3498,Z3498⟩⟩,⟨⟨Z644,Z4702,Z7846,Z644⟩,⟨(R u1 Z1663 1),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),(R Z5555 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3733,Z6875,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4046 u127 127),Z7154,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4854 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R (R Z5258 u86 86) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5750 u102 102) u120 120),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4226 u86 86),Z7514,(R u71 Z329 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z4939,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2212,(R Z5348 u117 117),Z2212,Z2212⟩,⟨(R Z3232 u64 64),(R Z5844 u120 120),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z497,(R (R Z4539 u102 102) u117 117),Z7728,Z497⟩,⟨Z1485,(R (R (R (R Z5072 u20 20) u84 84) u86 86) u127 127),Z1485,Z1485⟩,⟨Z2336,(R Z5456 u102 102),Z2336,Z2336⟩,⟨Z3570,Z6798,Z3570,Z3570⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4740 u102 102),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u114 Z1746 114),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u118 (R u114 Z2605 114) 118),(R Z5606 u102 102),(R u118 (R u114 Z2605 114) 118),(R u118 (R u114 Z2605 114) 118)⟩,⟨Z3789,Z6893,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4118 u127 127),Z7224,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z4873 u120 120),Z1046,Z1046⟩,⟨Z2044,(R Z5277 u86 86),Z2044,Z2044⟩,⟨(R u57 Z2943 57),(R Z5771 u120 120),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4274,Z7599,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u28 Z1302 28),(R Z4963 u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2238,(R Z5378 u117 117),Z2238,Z2238⟩,⟨Z3357,(R (R Z5871 u117 117) u127 127),Z3357,Z3357⟩⟩,⟨⟨Z544,(R Z4586 u127 127),Z7798,Z544⟩,⟨(R u62 Z1520 62),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2412,Z5474,Z2412,Z2412⟩,⟨Z3619,Z6817,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4761 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1821 36),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2646,Z5625,Z2646,Z2646⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,Z7011,(R u1 Z14 1)⟩,⟨(R u80 Z808 80),Z4794,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1871,(R (R Z5207 u86 86) u127 127),Z1871,Z1871⟩,⟨(R u36 Z2683 36),(R Z5710 u102 102),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z247,(R (R Z4154 u20 20) u84 84),Z7275,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z4904 u20 20) u84 84) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R (R Z5308 u86 86) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z5799 u120 120),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z450,Z4362,Z7638,Z450⟩,⟨Z1386,Z5016,Z1386,Z1386⟩,⟨Z2258,Z5401,Z2258,Z2258⟩,⟨Z3445,Z6719,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z590 80),(R Z4646 u127 127),Z7829,(R u80 Z590 80)⟩,⟨(R Z1602 u127 127),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5508 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3679,Z6859,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4000,Z7050,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4818,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5232 u86 86) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2839,(R (R Z5731 u102 102) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7380,(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z4922 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5329 u102 102),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3092 u64 64),(R Z5822 u127 127),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z482,Z4443,Z7697,Z482⟩,⟨(R u28 Z1410 28),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2290 u100 100),(R Z5427 u117 117),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3505,Z6756,Z3505,Z3505⟩⟩,⟨⟨Z650,(R Z4715 u117 117),Z7852,Z650⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5147 u20 20) u84 84) u102 102) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5580 u127 127),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3739,Z6879,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,Z7167,(R u65 Z64 65)⟩,⟨Z943,(R (R Z4858 u102 102) u127 127),Z943,Z943⟩,⟨(R u71 Z2012 71),(R (R Z5263 u86 86) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z5754,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4244 u86 86) u120 120),Z7535,(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z4945,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5363 u102 102),Z2219,Z2219⟩,⟨Z3318,(R Z5848 u117 117),Z3318,Z3318⟩⟩,⟨⟨Z515,(R (R Z4544 u102 102) u120 120),Z7769,Z515⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5077 u20 20) u84 84) u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5461 u102 102) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3586,Z6802,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z720 7),(R Z4748 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),(R (R Z5165 u20 20) u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2619,Z5610,Z2619,Z2619⟩,⟨Z3806,Z6897,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4127 u20 20) u84 84),Z7244,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z4879 u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5284 u86 86) u127 127),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2955 121),(R Z5780 u120 120),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4286,Z7605,(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4972,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z5382,Z2242,Z2242⟩,⟨Z3382,Z6057,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z549 28),Z4602,Z7802,(R u28 Z549 28)⟩,⟨Z1560,(R (R Z5095 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2420,Z5481,Z2420,Z2420⟩,⟨Z3644,Z6824,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4766 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u36 Z1825 36),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2652,Z5630,Z2652,Z2652⟩,⟨Z3854,Z6957,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7019,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4799,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5212 u86 86),Z1897,Z1897⟩,⟨Z2735,(R (R Z5716 u102 102) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4164 u20 20) u84 84),Z7283,(R Z294 u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z4908 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R (R Z5312 u86 86) u127 127),Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z5808 u120 120),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z4392,Z7658,Z459⟩,⟨(R Z1390 u92 92),(R Z5020 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2262 36),(R Z5411 u127 127),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3452,Z6725,Z3452,Z3452⟩⟩,⟨⟨Z620,(R Z4659 u117 117),Z7835,Z620⟩,⟨Z1606,(R (R Z5120 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5516,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3710,Z6864,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,Z7098,(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z4831,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5237 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z5736 u102 102),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z320 71),(R Z4203 u86 86),Z7396,(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R Z4930 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5337 u120 120),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z5831 u127 127),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z486,Z4462,Z7707,Z486⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2295,Z5434,Z2295,Z2295⟩,⟨Z3524,Z6760,Z3524,Z3524⟩⟩,⟨⟨(R Z673 u16 16),(R Z4722 u120 120),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R u65 Z1700 65),(R (R Z5152 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2589 114),(R Z5584 u120 120),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3759,Z6883,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,Z7185,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4864 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z5267 u86 86) u102 102) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5759,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4252 u86 86) u127 127),Z7549,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z4950,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R Z5369 u102 102) u117 117),Z2223,Z2223⟩,⟨Z3326,(R Z5852 u127 127),Z3326,Z3326⟩⟩,⟨⟨Z522,Z4554,Z7775,Z522⟩,⟨(R u62 Z1507 62),(R (R Z5081 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2402,Z5465,Z2402,Z2402⟩,⟨Z3596,Z6809,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4752 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1808,(R (R Z5170 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2626,Z5615,Z2626,Z2626⟩,⟨Z3824,Z6903,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4132 u20 20) u84 84),Z7259,(R Z189 u100 100)⟩,⟨Z1078,Z4884,Z1078,Z1078⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5289 u86 86) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2962 121),(R Z5784 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4300 u117 117),Z7613,(R u1 Z398 1)⟩,⟨(R u28 Z1342 28),Z4977,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2246,(R Z5387 u120 120),Z2246,Z2246⟩,⟨Z3388,Z6497,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z560 28),Z4616,Z7809,(R u28 Z560 28)⟩,⟨Z1577,(R (R Z5100 u20 20) u84 84),Z1577,Z1577⟩,⟨Z2428,Z5486,Z2428,Z2428⟩,⟨Z3651,Z6834,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z4773 u86 86) u102 102),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u36 Z1829 36),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2658,(R Z5635 u120 120),Z2658,Z2658⟩,⟨Z3861,Z6973,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,Z7031,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4804,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5219 u86 86) u120 120),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2743 u54 54),(R (R Z5722 u102 102) u120 120),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4178 u20 20) u84 84) u120 120),Z7287,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z4913 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z5317,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3058 121),(R (R Z5813 u117 117) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z470,Z4414,Z7668,Z470⟩,⟨(R u28 Z1395 28),(R Z5038 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2274,(R Z5415 u120 120),Z2274,Z2274⟩,⟨Z3458,Z6739,Z3458,Z3458⟩⟩,⟨⟨Z631,Z4667,Z7840,Z631⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5125 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2498 80),(R Z5540 u102 102),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3716,Z6868,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4035 u117 117),Z7145,(R u1 Z38 1)⟩,⟨(R u114 Z910 114),(R Z4849 u102 102),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1990 7),(R (R Z5243 u86 86) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5746 u102 102) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4212 u86 86) u102 102),Z7507,(R u71 Z325 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z4935 u86 86),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2198,Z5342,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5835 u120 120),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z490,(R Z4524 u102 102),Z7723,Z490⟩,⟨Z1469,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z5441,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,Z6772,Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4733 u20 20) u84 84),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1706,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1706,Z1706⟩,⟨(R u114 Z2596 114),(R Z5600 u102 102),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3763,Z6888,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R Z4106 u117 117),Z7215,Z87⟩,⟨Z1023,Z4868,Z1023,Z1023⟩,⟨Z2024,(R (R Z5273 u86 86) u117 117),Z2024,Z2024⟩,⟨(R u57 Z2938 57),(R Z5765 u120 120),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4262,Z7569,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z4957,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5373,Z2230,Z2230⟩,⟨Z3351,(R (R Z5867 u120 120) u127 127),Z3351,Z3351⟩⟩,⟨⟨Z535,Z4570,Z7783,Z535⟩,⟨(R u62 Z1515 62),(R (R Z5086 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2407,(R Z5470 u120 120),Z2407,Z2407⟩,⟨Z3613,Z6813,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4757 u20 20) u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u100 100),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2638,Z5620,Z2638,Z2638⟩,⟨Z3828,Z6909,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4138 u20 20) u84 84),Z7265,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,(R Z4888 u127 127),Z1090,Z1090⟩,⟨(R u57 Z2089 57),(R (R Z5294 u86 86) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5788 u127 127),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,Z7623,(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),Z4984,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2250 36),Z5392,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3422,Z6529,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z573 80),Z4624,Z7814,(R u80 Z573 80)⟩,⟨Z1581,(R (R Z5106 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2448 u127 127),Z5492,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3663,Z6849,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z799 80),(R Z4777 u86 86),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1833 36),(R (R Z5197 u86 86) u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2662,(R Z5646 u127 127),Z2662,Z2662⟩,⟨Z3866,Z6978,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,Z6990,(R u1 Z7 1)⟩,⟨(R u80 Z805 80),Z4789,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u36 Z1838 36),(R (R Z5204 u86 86) u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2671,(R (R Z5651 u120 120) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4150 u20 20) u84 84),Z7271,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4901 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5304 u86 86) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z5795 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4334,Z7630,(R u65 Z431 65)⟩,⟨Z1381,(R Z4990 u127 127),Z1381,Z1381⟩,⟨Z2255,Z5398,Z2255,Z2255⟩,⟨Z3430,Z6677,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z583 80),(R Z4640 u120 120),Z7826,(R u80 Z583 80)⟩,⟨Z1591,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1591,Z1591⟩,⟨(R Z2453 u127 127),(R (R Z5505 u117 117) u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3674,Z6856,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3990,Z7046,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4811,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5228 u86 86),Z1931,Z1931⟩,⟨Z2827,(R (R Z5728 u102 102) u117 117),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4184 u20 20) u84 84),Z7366,(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5325,Z2166,Z2166⟩,⟨(R u28 Z3080 28),(R Z5819 u117 117),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z479,Z4434,Z7683,Z479⟩,⟨(R u28 Z1404 28),(R (R Z5053 u117 117) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2284,Z5422,Z2284,Z2284⟩,⟨Z3500,Z6747,Z3500,Z3500⟩⟩,⟨⟨Z646,(R Z4706 u127 127),Z7847,Z646⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),Z5557,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3735,Z6876,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4050 u20 20) u84 84),Z7155,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z4855 u102 102) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z5259 u86 86) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,(R (R (R Z5751 u102 102) u120 120) u127 127),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),(R Z4228 u86 86),Z7517,(R u71 Z330 71)⟩,⟨Z1235,(R Z4941 u102 102),Z1235,Z1235⟩,⟨Z2213,(R Z5349 u120 120),Z2213,Z2213⟩,⟨(R Z3233 u64 64),Z5845,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4540 u102 102) u117 117),Z7729,Z500⟩,⟨Z1487,(R (R Z5073 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2339,(R Z5457 u102 102),Z2339,Z2339⟩,⟨Z3581,Z6799,Z3581,Z3581⟩⟩,⟨⟨Z705,Z4741,Z705,Z705⟩,⟨(R u114 Z1758 114),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z5607 u102 102) u127 127),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3801,Z6894,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4123 u20 20) u84 84) u86 86),Z7226,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z4874,Z1049,Z1049⟩,⟨(R u36 Z2047 36),(R Z5278 u86 86),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2945 57),Z5772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4278,Z7601,(R u71 Z366 71)⟩,⟨Z1313,Z4964,Z1313,Z1313⟩,⟨Z2239,(R Z5379 u120 120),Z2239,Z2239⟩,⟨Z3373,(R (R Z5872 u120 120) u127 127),Z3373,Z3373⟩⟩,⟨⟨Z545,Z4590,Z7799,Z545⟩,⟨Z1553,(R (R Z5092 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2413,(R Z5477 u117 117),Z2413,Z2413⟩,⟨Z3620,Z6818,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4763 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1822 36),(R (R Z5185 u20 20) u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,Z5627,Z2647,Z2647⟩,⟨Z3835,Z6950,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7014,(R u1 Z15 1)⟩,⟨(R u80 Z809 80),(R Z4796 u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1879,(R Z5208 u86 86),Z1879,Z1879⟩,⟨(R u114 Z2694 114),(R Z5712 u102 102),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z263,(R (R Z4156 u20 20) u84 84),Z7276,Z263⟩,⟨(R u7 Z1141 7),(R (R Z4905 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z5800,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z452,(R Z4366 u127 127),Z7639,Z452⟩,⟨Z1387,(R Z5017 u117 117),Z1387,Z1387⟩,⟨(R u36 Z2259 36),(R Z5402 u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3446,Z6720,Z3446,Z3446⟩⟩,⟨⟨(R Z596 u92 92),(R Z4648 u127 127),Z7830,(R Z596 u92 92)⟩,⟨(R Z1603 u127 127),(R (R Z5117 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5511,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3696,Z6860,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,Z7052,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4825 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5233 u86 86),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2842,(R Z5733 u102 102),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R Z4192 u86 86),Z7389,(R u7 Z317 7)⟩,⟨Z1182,(R Z4923 u86 86),Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),Z5333,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z5828 u117 117),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z483,Z4450,Z7701,Z483⟩,⟨(R u28 Z1413 28),(R (R (R Z5059 u20 20) u84 84) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2292 u100 100),(R Z5428 u120 120),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3506,Z6757,Z3506,Z3506⟩⟩,⟨⟨Z651,(R (R Z4718 u117 117) u127 127),Z651,Z651⟩,⟨(R u65 Z1694 65),(R (R Z5148 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R (R Z5581 u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z6880,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,Z7168,(R u65 Z65 65)⟩,⟨Z958,Z4859,Z958,Z958⟩,⟨(R u71 Z2013 71),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5756,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4248 u86 86),Z7539,Z334⟩,⟨(R u121 Z1265 121),Z4947,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z5365 u102 102),Z2220,Z2220⟩,⟨Z3321,(R (R Z5849 u117 117) u127 127),Z3321,Z3321⟩⟩,⟨⟨Z517,(R (R Z4550 u102 102) u127 127),Z7771,Z517⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5078 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5462 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3589,Z6803,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z4749,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5167 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2620,Z5612,Z2620,Z2620⟩,⟨Z3808,Z6898,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4128 u20 20) u84 84),Z7245,(R u36 Z159 36)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z4880 u120 120),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5285 u86 86),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z5781,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4288,Z7607,(R u71 Z370 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z4974,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,Z5383,Z2243,Z2243⟩,⟨Z3384,Z6081,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z554 28),(R Z4607 u117 117),Z7803,(R u28 Z554 28)⟩,⟨Z1563,(R (R Z5097 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2425,Z5483,Z2425,Z2425⟩,⟨Z3645,Z6827,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z790 80),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u36 Z1826 36),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2655,(R Z5631 u127 127),Z2655,Z2655⟩,⟨Z3858,Z6962,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,Z7027,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4800,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R Z5214 u86 86),Z1908,Z1908⟩,⟨Z2738,(R Z5717 u102 102),Z2738,Z2738⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4170 u20 20) u84 84),Z7284,(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5313,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z5810 u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z461,Z4396,Z7660,Z461⟩,⟨(R Z1391 u92 92),Z5021,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,(R (R Z5412 u117 117) u120 120),Z2269,Z2269⟩,⟨Z3454,Z6726,Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z4660 u117 117),Z7837,Z621⟩,⟨(R u28 Z1607 28),(R (R Z5122 u20 20) u84 84),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2485,(R Z5517 u117 117),Z2485,Z2485⟩,⟨Z3712,Z6865,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,Z4020,Z7107,Z35⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4834 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1984 7),(R Z5239 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,(R (R Z5737 u102 102) u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z321 71),(R Z4204 u86 86),Z7496,(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R Z4932 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z5338,Z2189,Z2189⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z5832 u117 117) u120 120),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z487,Z4464,Z7713,Z487⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2310,Z5436,Z2310,Z2310⟩,⟨Z3531,Z6761,Z3531,Z3531⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4724 u120 120),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u65 Z1701 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2590 114),(R Z5586 u127 127),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3760,Z6884,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,Z7203,(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z4865 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5269 u86 86),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2933 57),Z5761,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4254,Z7557,(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R Z4951 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,(R (R Z5370 u102 102) u120 120),Z2224,Z2224⟩,⟨Z3335,(R Z5864 u117 117),Z3335,Z3335⟩⟩,⟨⟨Z523,Z4556,Z7777,Z523⟩,⟨(R u62 Z1509 62),(R (R Z5083 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2404,Z5466,Z2404,Z2404⟩,⟨Z3609,Z6810,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4753 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1813 u100 100),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,(R Z5616 u127 127),Z2632,Z2632⟩,⟨Z3825,Z6905,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4134 u20 20) u84 84),Z7261,(R (R Z190 u84 84) u100 100)⟩,⟨Z1079,(R Z4885 u117 117),Z1079,Z1079⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5290 u86 86),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2963 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4303 u120 120),Z7614,(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),(R Z4978 u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2247 36),Z5388,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3390,Z6513,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z562 28),(R Z4618 u127 127),Z7810,(R u28 Z562 28)⟩,⟨Z1578,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1578,Z1578⟩,⟨Z2429,(R Z5487 u127 127),Z2429,Z2429⟩,⟨Z3653,Z6835,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z796 80),(R Z4774 u86 86),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u36 Z1830 36),(R Z5193 u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2659,Z5636,Z2659,Z2659⟩,⟨Z3862,Z6974,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u20 20) u84 84),Z7032,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4806,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5220 u86 86),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z2744 u54 54),(R Z5723 u102 102),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4179 u20 20) u84 84) u120 120),Z7288,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z4914 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,Z5318,Z2160,Z2160⟩,⟨(R u121 Z3059 121),(R Z5814 u120 120),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,Z4416,Z7678,Z472⟩,⟨(R u28 Z1397 28),(R Z5039 u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2275,(R (R Z5416 u120 120) u127 127),Z2275,Z2275⟩,⟨Z3489,Z6740,Z3489,Z3489⟩⟩,⟨⟨Z632,Z4668,Z7843,Z632⟩,⟨(R u80 Z1640 80),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5544,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3718,Z6869,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4038 u120 120),Z7146,(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4850 u102 102),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u7 Z1992 7),(R (R Z5244 u86 86) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z5747 u102 102) u117 117) u120 120),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4222 u86 86),Z7508,(R u71 Z326 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z4936 u86 86) u127 127),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2204,Z5344,Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5836 u120 120) u127 127),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z491,(R Z4526 u102 102),Z7724,Z491⟩,⟨Z1470,(R (R (R (R Z5069 u20 20) u84 84) u86 86) u117 117),Z1470,Z1470⟩,⟨(R Z2319 u46 46),(R Z5442 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3547,Z6776,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z679 80),(R Z4734 u86 86),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1712,(R (R Z5157 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u118 (R u114 Z2598 114) 118),(R Z5601 u102 102),(R u118 (R u114 Z2598 114) 118),(R u118 (R u114 Z2598 114) 118)⟩,⟨Z3764,Z6889,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4107 u117 117),Z7218,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4869,Z1032,Z1032⟩,⟨Z2030,(R (R Z5274 u86 86) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z5766,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4264,Z7584,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),Z4959,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z5374,Z2233,Z2233⟩,⟨Z3352,(R Z5868 u127 127),Z3352,Z3352⟩⟩,⟨⟨Z540,(R Z4575 u117 117),Z7787,Z540⟩,⟨(R u62 Z1516 62),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2408,Z5471,Z2408,Z2408⟩,⟨Z3614,Z6814,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4758 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,(R (R Z5176 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2642,(R Z5622 u120 120),Z2642,Z2642⟩,⟨Z3829,Z6911,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4139 u20 20) u84 84),Z7266,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),(R Z4897 u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2095 57),(R (R Z5295 u86 86) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5791,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4310 u127 127),Z7624,(R u65 Z424 65)⟩,⟨(R u28 Z1350 28),Z4986,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2251 36),(R Z5393 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3424,Z6585,Z3424,Z3424⟩⟩,⟨⟨Z576,(R Z4634 u117 117),Z7817,Z576⟩,⟨Z1582,(R (R Z5107 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2449,(R Z5493 u127 127),Z2449,Z2449⟩,⟨Z3666,Z6851,Z3666,Z3666⟩⟩,⟨⟨(R u80 Z800 80),(R Z4779 u86 86),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1834 36),(R Z5198 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2663,(R (R Z5647 u117 117) u120 120),Z2663,Z2663⟩,⟨Z3868,Z6980,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34048 ok34048)
