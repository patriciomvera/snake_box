import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s39795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8560081965106489327636) (lf 90117)) (node (lf 12148121769) (lf 13690830920) (lf 12148121769) (lf 12148121769)) (node (lf 1663051) (lf 1008900880974168108) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1117015860944044122) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92368641532038) (lf 15033491552) (lf 8560181056392919564330) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 6346436651858344083484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 7896071256936496496698) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 1130514566540247052) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 126452897726536) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 9371954881531346681884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745549) (lf 9371954901322555981888) (lf 745549) (lf 745549)) (node (lf 8121032793) (lf 1130512369932877872) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 98967321215016) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8265096200508301541416) (lf 5033746499) (lf 5033746499)) (node (lf 15906709733) (lf 1080976068271882316) (lf 15906709733) (lf 15906709733)) (node (lf 3244315) (lf 8560181037701221892104) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3285391) (lf 7305631313796454940698) (lf 1597573)) (node (lf 1368103) (lf 131955086458956) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9150666019036560490540) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 1144050653250650202) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 756690508633669660) (lf 8781695110963702595632) (lf 112711552868493)) (node (lf 130304007577741) (lf 7822230220953321111580) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 1144016568389943354) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194345) (lf 1130511268676403222) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 1080980467862077524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 8486276985408123666472) (lf 3557187605) (lf 3557187605)) (node (lf 69825364451407) (lf 963886874261880904) (lf 69825364451407) (lf 69825364451407)) (node (lf 1720444884563640414) (lf 1130525565817438282) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 105564659515436) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1116985074618417192) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 9150548947436481200212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260715) (lf 7969660049559096819724) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7453232291282698944544) (lf 1409392645)) (node (lf 7046766631) (lf 128657222615126) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 1116991671688036404) (lf 1695947) (lf 1695947)) (node (lf 15906676909) (lf 9371999958209550696550) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 810740301231980584) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1053928081825792028) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 1035933474257174592) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248516) (lf 131950724382810) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058732654632) (lf 8486340035802906968104) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9371954918370892693662) (lf 136347495645256) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3416479) (lf 5903624711100845686792) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884652048) (lf 117659824472116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276495052932) (lf 7896017206044386557996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076843046387410583718) (lf 9371972926716181774420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211577) (lf 7453232280287582666764) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122439) (lf 11543830572) (lf 8560081975002093977638) (lf 1122439)) (node (lf 1044931881915957384) (lf 139653010145376) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16175079569) (lf 1008905279020679220) (lf 16175079569) (lf 16175079569)) (node (lf 110621361578709332567638062) (lf 1103492968507588616) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 98965375221812) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 9150539909450900865052) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 9150539929242110165056) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 1103492970520854566) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 98966515908636) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581215) (lf 92365017120808) (lf 1581215) (lf 1581215)) (node (lf 15369789603) (lf 1080992560946430024) (lf 15369789603) (lf 15369789603)) (node (lf 3211535) (lf 7231889363602151653384) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1053936877918814252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 1144031961552732246) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408201) (lf 8560262104693537964044) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286727) (lf 3457381) (lf 8781623037976501747732) (lf 286727)) (node (lf 15369412777) (lf 15033172040) (lf 15369412777) (lf 15369412777)) (node (lf 99740291233317385855918090) (lf 1116987273641672748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080992019110461608) (lf 1080989262411497562) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 614411) (lf 15436144742) (lf 8560199070791429079082) (lf 614411)) (node (lf 1417261) (lf 756690505345335324) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 1035930175722291258) (lf 5704818709) (lf 5704818709)) (node (lf 9372026984762366017710) (lf 1130488178797658132) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 136348502523976) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8855473069064303984668) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 9150620994035402981440) (lf 794653) (lf 794653)) (node (lf 136905708437736) (lf 1130531061630828592) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86322065875085) (lf 112161460944936) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 9150539916047970631720) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8634085144969901506636) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 8191327221019652587528) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3408241) (lf 7453250302382673575962) (lf 1597575)) (node (lf 10847144907794593103878) (lf 14227816532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480325) (lf 8264979113515059462196) (lf 15906480325) (lf 15906480325)) (node (lf 9224444023324234498218) (lf 9371981940512506298464) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6346382602072256233604) (lf 918820095219302428) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 837755298638151708) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 9150620990736868098106) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 1130525562327777302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981046450943836164) (lf 1008923973604081750) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466535) (lf 9371720700947792756776) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 1053958868151468104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204310388959) (lf 1103509466550960216) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319071) (lf 117659287601196) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 9150593959243499175976) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 1053958868151517268) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440941) (lf 7453160222693544607756) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122437) (lf 3416479) (lf 8560172043696106668064) (lf 1122437)) (node (lf 57727649128457) (lf 15033172058) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 918833286070501428) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 9372063010803357253738) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 92368305602600) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 918820091930968092) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1144019866924679232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 1130496975696117792) (lf 2056403) (lf 2056403))) (node (node (lf 1252047976952643590) (lf 1080987065200279648) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 32439015923739) (lf 7527136365566029725736) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 1080987063388209224) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 123705863954589) (lf 126455917625396) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 9371783753541599313964) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 9371981933915436531796) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 7453277316283856453644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 12483387450) (lf 8191264187117543702566) (lf 1122313)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069697327248) (lf 1080962874132348980) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140203907735787) (lf 1130531058946473992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731789) (lf 1008905281906409524) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766697) (lf 9150548916650155622428) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867454570708) (lf 8634040102376557953088) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 7986798679) (lf 1130531060959739942) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 112160655638556) (lf 87421711769747) (lf 87421711769747)) (node (lf 2089147) (lf 1053934678895558696) (lf 2089147) (lf 2089147)) (node (lf 15772442819) (lf 954875277229064268) (lf 15772442819) (lf 15772442819)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223))) (node (node (lf 1859747) (lf 12885491776) (lf 1859747) (lf 1859747)) (node (lf 48933166964805) (lf 954857685043019820) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 8855464093750886432854) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 7453178241490100633620) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 7453250300183650320406) (lf 286739)) (node (lf 15369347205) (lf 16107044936) (lf 15369347205) (lf 15369347205)) (node (lf 129206375243971) (lf 9150611975841031946284) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1080990361923141722) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 15704342539) (lf 7453367408067613327408) (lf 1663115)) (node (lf 164929965760524) (lf 7084324429206577840156) (lf 164929965760524) (lf 164929965760524)) (node (lf 117112149942421) (lf 8412670162993851039802) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372022478413690945710) (lf 1130514567077117972) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 112159514902604) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9371999917527620468764) (lf 12148170915) (lf 12148170915)) (node (lf 12839366270349736509468) (lf 9150666030031676768320) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 2089211) (lf 1130525565414785092) (lf 2089211) (lf 2089211))) (node (node (lf 87971467575436) (lf 123156577386536) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 8634040089182418419752) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 9150611993433217990732) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211559) (lf 5682263784414951669772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3359091) (lf 8560172040397571784730) (lf 1335443)) (node (lf 15503515811) (lf 128657088397396) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 9150449850652492824628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 9372063005305799114848) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046286980775231620) (lf 1035913685531148316) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 7527136358968959959068) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 9150666026733141884986) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 123154631229530) (lf 99516339626117) (lf 99516339626117)) (node (lf 2023591) (lf 8264952085320225423400) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 1008923970718318664) (lf 140202833862871) (lf 140202833862871)) (node (lf 3187075) (lf 1130534363252768862) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 128654404042796) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 9150611973642008690728) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 8412724220483030745172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211569) (lf 7453178237092054122508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 8560199065293870940192) (lf 13221601413)) (node (lf 15637749927) (lf 16107044954) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 9371864822732938641460) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 1130485978969063432) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 1080956278874701864) (lf 1302667) (lf 1302667)) (node (lf 62125695672337) (lf 8855355975473992138780) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 8633995066380284166208) (lf 66526426882133) (lf 66526426882133)) (node (lf 1728691) (lf 1130514567882424352) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1053968765702455398) (lf 14429642899) (lf 14429642899)) (node (lf 12550824091) (lf 8412580081105698816040) (lf 12550824091) (lf 12550824091)) (node (lf 123709958062240) (lf 1053967664244621384) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293449) (lf 7453178234893030866952) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454621) (lf 139650057355316) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821732469624815622) (lf 8486367059599694495788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9150666041026793046100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 1138760) (lf 8560262118987189125158) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 136354877866086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8486511179185817124916) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 1130485979237498892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1053928081825939484) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007638) (lf 1008911876090445888) (lf 136354476007638) (lf 136354476007638)) (node (lf 2040055) (lf 1130512369530224682) (lf 2040055) (lf 2040055))) (node (node (lf 711654513434574986) (lf 123155772080156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 7822338313941447966760) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 8855392030659290234956) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162391) (lf 7305793433487435923464) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 12885639232) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 8634031084182186917932) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404901) (lf 9371981935014948159574) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490133) (lf 7305631310497920057364) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 8191327228716233981974) (lf 1106053)) (node (lf 1026915284316078212) (lf 117661435084876) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1053955576194228362) (lf 9371981911925203976236) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1630363545428901930) (lf 1117021358502264922) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000833945388945089052676) (lf 16644104312) (lf 8191264192615101841456) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 774704903854850076) (lf 11611234445) (lf 11611234445)) (node (lf 9002984002601856041108) (lf 1035930175722438714) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662138928) (lf 1130488178931875862) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 116557561413716) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 7822194198753371848744) (lf 1466515) (lf 1466515)) (node (lf 53332690001999) (lf 112156226453576) (lf 53332690001999) (lf 53332690001999)) (node (lf 2007277) (lf 1130531063107223622) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 131952670539816) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1008898681950912552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 8265105231896812109908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8560199061995336056858) (lf 1089541)) (node (lf 3288670247) (lf 14362034262) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 98962086887476) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 9150666049822886068324) (lf 16175177957) (lf 16175177957))) (node (node (lf 647185) (lf 1144000076588236828) (lf 8781695132953935151192) (lf 647185)) (node (lf 1450159) (lf 9150449837458353291292) (lf 1450159) (lf 1450159)) (node (lf 122609976631447) (lf 963875879145504832) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 1130512368456482842) (lf 2056437) (lf 2056437))) (node (node (lf 810733704834072708) (lf 126453166162010) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705077) (lf 9150395800859894513704) (lf 8120705077) (lf 8120705077)) (node (lf 1144037465621446862) (lf 123151745499208) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 9150638995239772962856) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 9150593983432754987092) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 7305631306099873546252) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 10470088732) (lf 8781695102167609573408) (lf 73735)) (node (lf 11879653513) (lf 126458870415456) (lf 11879653513) (lf 11879653513)) (node (lf 16175079631) (lf 9150539922645040398388) (lf 16175079631) (lf 16175079631)) (node (lf 69826438291535) (lf 1130496974085505032) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 1080958477897957420) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191848) (lf 954848888949997596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287332425) (lf 8265096213702441074752) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007253) (lf 1130496976098770982) (lf 2007253) (lf 2007253))) (node (node (lf 50029859676187) (lf 1117024658043895920) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953542831) (lf 9371810772940340330536) (lf 12953542831) (lf 12953542831)) (node (lf 7181492323) (lf 1053968763756265544) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 6494001586253917896712) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453079196) (lf 117660227125306) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486173379) (lf 954857684640268332) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500754985) (lf 1035945568885227606) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 7969903243938975268876) (lf 3227975) (lf 3227975)))) (node (node (node (lf 756683911430455428) (lf 14362402902) (lf 7969876238833885413418) (lf 756683911430455428)) (node (lf 129205167038635) (lf 139653681234026) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 8855473082258443518004) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 1130496974353940492) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187981) (lf 1116998269764829248) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 8412724189696705167388) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107521051) (lf 1116998268757950528) (lf 6107521051) (lf 6107521051)) (node (lf 16577781975) (lf 1130525563669954602) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 12953452704) (lf 8486421100596199784488) (lf 12953452704) (lf 12953452704)) (node (lf 195720049893444) (lf 1008918473160212556) (lf 195720049893444) (lf 195720049893444)) (node (lf 3293463) (lf 8781532959386884407304) (lf 3293463) (lf 3293463))) (node (node (lf 15369314467) (lf 128655746220096) (lf 15369314467) (lf 15369314467)) (node (lf 57729259970569) (lf 963864884297777196) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1026943867054456922) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178845) (lf 8560036929110215540756) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 7453367392674450538516) (lf 155653)) (node (lf 11611218053) (lf 14227767368) (lf 11611218053) (lf 11611218053)) (node (lf 58829979623499) (lf 1026915279752085548) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803241) (lf 1144037459110920282) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 106507) (lf 15033524320) (lf 8781541985277836836906) (lf 106507)) (node (lf 8633913991695816810634) (lf 756690504137375772) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5973385299) (lf 8486367067296275890234) (lf 5973385299) (lf 5973385299)) (node (lf 140203773452495) (lf 1130525561656688652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1319057) (lf 126453166161992) (lf 1319057) (lf 1319057)) (node (lf 8855301943827497287824) (lf 9150611967044938924060) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 745501) (lf 9150611986836148224064) (lf 745501) (lf 745501)) (node (lf 1693419988264484952) (lf 1103492971191943216) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18143888187405) (lf 102265856147496) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 8412670153098246389800) (lf 5570617411) (lf 5570617411)) (node (lf 15638241477) (lf 1117004865827717196) (lf 15638241477) (lf 15638241477)) (node (lf 3277083) (lf 8191264170624869285896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3309935) (lf 7453205266386399789082) (lf 1138823)) (node (lf 10846892702916925472774) (lf 136353133035596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996941) (lf 9372026947921477763116) (lf 5167996941) (lf 5167996941)) (node (lf 131407411765419) (lf 9150612004428334268512) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 15906218125) (lf 810733700873879580) (lf 15906218125) (lf 15906218125)) (node (lf 48934106488855) (lf 9150611983537613340730) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 1130512368188047382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 1080980468130512980) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 8633850937998068514856) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364451359) (lf 116554273030216) (lf 69825364451359) (lf 69825364451359)) (node (lf 210015244697710) (lf 1130531063375659082) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6375596055) (lf 11543314476) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1144006672785293352) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 1008922871206723668) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309867) (lf 8191020978444014092300) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 7453250305681208459296) (lf 4630618117)) (node (lf 57727112241161) (lf 131955757547606) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695943) (lf 1144013269854912564) (lf 1695943) (lf 1695943)) (node (lf 15906480301) (lf 9150666050922397696102) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 864783496760524840) (lf 647215) (lf 647215)) (node (lf 1433767) (lf 1116978477548503068) (lf 1433767) (lf 1433767)) (node (lf 9076798002144061571270) (lf 1053947873035092032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 1130531060154433562) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 136348502523994) (lf 1237015) (lf 1237015)) (node (lf 171531867521064) (lf 9150422822457658785832) (lf 171531867521064) (lf 171531867521064)) (node (lf 1144036915261587614) (lf 139646433181768) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3449251) (lf 7453151213295266594824) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919820304) (lf 12080332852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 9150395803058917769260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 8634112170965712289876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227961) (lf 7231889365801174908940) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 7453367402570055188518) (lf 1237127)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 131956429406412) (lf 1026919677798596660) (lf 131956429406412) (lf 131956429406412)) (node (lf 110621361578709332299202606) (lf 1130514566271811592) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 918833289358835764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783081) (lf 9371900838335818137628) (lf 106114751783081) (lf 106114751783081)) (node (lf 136903762043093) (lf 9371900858127027437632) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147479) (lf 1130514568285077542) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2089153) (lf 1008898681950765096) (lf 2089153) (lf 2089153)) (node (lf 15772475619) (lf 1144042956669141064) (lf 15772475619) (lf 15772475619)) (node (lf 3244303) (lf 7453250292487068925960) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 131953878499386) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 1116987273641525292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 8486511197877514797142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 6272586620770541846548) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 7453205264187376533526) (lf 155659)) (node (lf 15369314437) (lf 15301640264) (lf 15369314437) (lf 15369314437)) (node (lf 99740291233317385788735498) (lf 1144008871808548908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 1117018059967332442) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155211) (lf 15435874315) (lf 8781559999676346351658) (lf 1155211)) (node (lf 26941055131661) (lf 8264898035527627112476) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 1144016568389795898) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8855513644349823500462) (lf 1130491477332590612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 136348770959432) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 9150620974244193681436) (lf 3959840787) (lf 3959840787)) (node (lf 696397) (lf 8855491103254022799424) (lf 696397) (lf 696397)) (node (lf 136905708437720) (lf 1130534360165761072) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521223348365) (lf 116559507521576) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 9371900844932887904296) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 8855446073854818779212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277089) (lf 8560262102494514708488) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3441009) (lf 7453277323980437848090) (lf 1204363)) (node (lf 11342766243) (lf 123159530176596) (lf 11342766243) (lf 11342766243)) (node (lf 13758931085) (lf 7527136372163099492404) (lf 13758931085) (lf 13758931085)) (node (lf 9224444023324234301610) (lf 8855491120846208843872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 85771235835932) (lf 8781695121958818873412) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 8264979100320919928860) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 9371981919621785370682) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177905) (lf 1130531059885998102) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339626131) (lf 1080981567373705302) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466519) (lf 810740296735686696) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 1080980466318344264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114783983) (lf 1130531064315183192) (lf 17114783983) (lf 17114783983))) (node (node (lf 14966595743) (lf 11543461932) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 9371954888128416448552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 1080980466318393428) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 6272586616372495335436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 7453376406470775062560) (lf 13221568645)) (node (lf 7046766601) (lf 15301640282) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 8265060178308352278580) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574827) (lf 9372063014101892137072) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302673) (lf 1026913083346157608) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8265060165114212745244) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 1130500274231050272) (lf 2056371) (lf 2056371))) (node (node (lf 1252047977422446598) (lf 1117015862219309152) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 172627285393434) (lf 7822284270745919422504) (lf 172627285393434) (lf 172627285393434)) (node (lf 123710025179297) (lf 1117015860944044104) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 7453160220494521352200) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454623) (lf 128654940913716) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 864785691287486508) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8855491114249139077204) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 7453367388276404027404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 12886007872) (lf 8560199068592405823526) (lf 40134926016521)) (node (lf 58827831894059) (lf 139653278580836) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429406352) (lf 1116991671688183860) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192090831) (lf 1130534357481406472) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 1080962875944468532) (lf 3288473613) (lf 3288473613)) (node (lf 97318390276241) (lf 1008892084881145884) (lf 97318390276241) (lf 97318390276241)) (node (lf 123159866687700) (lf 8855401031261475225664) (lf 123159866687700) (lf 123159866687700)) (node (lf 17114800375) (lf 1130534359494672422) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (node (lf 2089135) (lf 1080956277062434856) (lf 2089135) (lf 2089135)) (node (lf 15772442787) (lf 8265096220299510841420) (lf 15772442787) (lf 15772442787)) (node (lf 3178773) (lf 7453277314084833198088) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 112163071557696) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 9150611998930776129622) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293515) (lf 7969687075554907602964) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7969759134248457289750) (lf 548883)) (node (lf 15369412741) (lf 16643981384) (lf 15369412741) (lf 15369412741)) (node (lf 129206509461699) (lf 8634112148975479734316) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 1117019159478976602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 15704612970) (lf 7453376415266868084784) (lf 1155085)) (node (lf 11879686315) (lf 774704902646890524) (lf 11879686315) (lf 11879686315)) (node (lf 119311307415701) (lf 9150539925943575281722) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 1130525562193559572) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1008918476045942860) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9150666010240467468316) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 9372026958916594040896) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427))) (node (node (lf 86321998758028) (lf 125355600674856) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 8855401018067335692328) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 8634112166567665778764) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227943) (lf 5903624713299868942348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7453376403172240179226) (lf 1597587)) (node (lf 15503581351) (lf 131955623329876) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 9371810779537410097204) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 8855473108646722584676) (lf 15906726117) (lf 15906726117))) (node (node (lf 139275) (lf 1053928084040663068) (lf 8781695123058330501190) (lf 139275)) (node (lf 7449468967) (lf 7822284264148849655836) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 9372062984415078187066) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 125353386082394) (lf 117108525670533) (lf 117108525670533)) (node (lf 2023575) (lf 8486313014205142695976) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 1053959967663112264) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 1302679) (lf 136350985551916) (lf 1302679) (lf 1302679)) (node (lf 125908377247941) (lf 8855473075661373751336) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 8486511196778003169364) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244337) (lf 7969687071156861091852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3473791) (lf 8781559994178788212768) (lf 1220741)) (node (lf 97318121824393) (lf 16643981402) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 954862083089530932) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833871) (lf 1130488177992351752) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 94567328710700) (lf 1433739) (lf 1433739)) (node (lf 62126769446953) (lf 9150503880653881835548) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 9150503900445091135552) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 1130525562998865952) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 1080992560946429959) (lf 14429708439) (lf 14429708439)) (node (lf 12550758555) (lf 8633941009990616088616) (lf 12550758555) (lf 12550758555)) (node (lf 1859683) (lf 1080989262411497544) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 7453205256490795139080) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454609) (lf 105565599039546) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 9150449846254446313516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 9372026969911710318676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 8191246158425383026700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 13691347020) (lf 8781695105466144456742) (lf 9740205152082650513412)) (node (lf 90068884532267570048622602) (lf 139653412798566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 8855446060660679245876) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 1130488178260787212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 1080966174479351866) (lf 9731940489) (lf 9731940489)) (node (lf 106114751733905) (lf 1080949679992815644) (lf 106114751733905) (lf 106114751733905)) (node (lf 136354476007636) (lf 1026926274868363328) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783975) (lf 1103492970789290026) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402579759242) (lf 125354795368476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362477601) (lf 918826689000734760) (lf 4362477601) (lf 4362477601)) (node (lf 195720049893474) (lf 9150539935839179931724) (lf 195720049893474) (lf 195720049893474)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 8855392013067104190508) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 9150666042126304673878) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 7453205263087864905748) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 8560262110191096102934) (lf 1138821)) (node (lf 1026919682362589316) (lf 13690945612) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1053954476615417994) (lf 8855491092258906521644) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1630361895557480490) (lf 1144042956669141082) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 8781560002974881234992) (lf 81000834017446539126980612)) (node (lf 15906218155) (lf 8486276978811053899804) (lf 15906218155) (lf 15906218155)) (node (lf 1098995421161226388) (lf 1053944574500356154) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 202317723713584) (lf 1130491477466808342) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161207443) (lf 1008922873824018516) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 7895981175048344272936) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701911) (lf 1008918473160097864) (lf 69825498701911) (lf 69825498701911)) (node (lf 16779215084) (lf 1130534361642156102) (lf 16779215084) (lf 16779215084))) (node (node (lf 2214846487) (lf 136350717116456) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1035920280117788712) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8486466160781729382484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3375481) (lf 8191327230915257237530) (lf 872488965)) (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1008905279020531764) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 9372026978707803340900) (lf 16175177933) (lf 16175177933))) (node (node (lf 253963) (lf 774711497837576199) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 918820090991411228) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 105559156654144) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 1103492969715548186) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 128649974726663) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120606761) (lf 9371756729744811786280) (lf 8120606761) (lf 8120606761)) (node (lf 1008928926440472734) (lf 126450683035720) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 53328528793629) (lf 12080185396) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276964839618) (lf 9150666016837537234984) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266394310) (lf 9371954912317672259668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391797) (lf 7453205258689818394636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 10470121500) (lf 7453250308979743342630) (lf 188423)) (node (lf 15637815465) (lf 128657893703776) (lf 15637815465) (lf 15637815465)) (node (lf 16175079629) (lf 963869282344288308) (lf 16175079629) (lf 16175079629)) (node (lf 69826438291503) (lf 1130500272620437512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 1116987274648551468) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 8265096193911231774748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 8412670166292385923136) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007221) (lf 1130500274633703462) (lf 2007221) (lf 2007221))) (node (node (lf 32437539397651) (lf 1144050653854679160) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953542815) (lf 918826688061177896) (lf 12953542815) (lf 12953542815)) (node (lf 15504023779) (lf 1080990361923141704) (lf 15504023779) (lf 15504023779)) (node (lf 3260685) (lf 7453232278088559411208) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880453079184) (lf 12482986042) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023044291) (lf 94564040376364) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273269289) (lf 1053959967663145046) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260743) (lf 8191264172823892541452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 14362435670) (lf 8560172049193664806954) (lf 79174032212100)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134467) (lf 9150639001836842729524) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 1130500272888872972) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 112159514787912) (lf 10805715081) (lf 10805715081)) (node (lf 7084346957107568115856) (lf 8634085118581622439964) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232909840411) (lf 1144019866924826688) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023655) (lf 1130531061228175402) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9150503887250951602216) (lf 1597507) (lf 1597507)) (node (lf 15638241507) (lf 1026932871938129996) (lf 15638241507) (lf 15638241507)) (node (lf 3326231) (lf 7453376393276635529224) (lf 3326231) (lf 3326231))) (node (node (lf 12148121763) (lf 131954281152576) (lf 12148121763) (lf 12148121763)) (node (lf 57730333745161) (lf 8265105209906579554348) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915945) (lf 1035951066443415642) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211615) (lf 7453250299084138692628) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 8191327227616722354196) (lf 286725)) (node (lf 15369347241) (lf 14362001480) (lf 15369347241) (lf 15369347241)) (node (lf 99739700883462732043010058) (lf 1035922479141044268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 1035953265466703962) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 221195) (lf 15301927012) (lf 7969903260431649685546) (lf 221195)) (node (lf 8633913990596238000266) (lf 7527028272577902870556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973385285) (lf 9150449853951027707962) (lf 5973385285) (lf 5973385285)) (node (lf 140203773452463) (lf 1130534357749841932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450129) (lf 128652189450312) (lf 1450129) (lf 1450129)) (node (lf 8855301943827363070096) (lf 9371972895929856196636) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 794709) (lf 8634112159970596012096) (lf 794709) (lf 794709)) (node (lf 136905775456473) (lf 1130514568956166192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521223397525) (lf 105564391079976) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 8634031081983163662376) (lf 6644359235) (lf 6644359235)) (node (lf 15906676933) (lf 1144026463994593356) (lf 15906676933) (lf 15906676933)) (node (lf 3178785) (lf 8560199052099731406856) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7969714100451206758426) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 139651667968076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 9372062976718496792620) (lf 13758980293) (lf 13758980293)) (node (lf 129207851638955) (lf 8634112177562782056544) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 837755301926486044) (lf 8560181070686570725444) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 8264952078723155656732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 8634112156672061128762) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194289) (lf 1103492969447112726) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801187861) (lf 1117009265149542484) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170901) (lf 8855211866882985787432) (lf 12148170901) (lf 12148170901)) (node (lf 69825364418639) (lf 1008922871206674504) (lf 69825364418639) (lf 69825364418639)) (node (lf 210015244697694) (lf 1130534361910591562) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10805829787) (lf 112161729380396) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8634085125178692206632) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 1026937269984641108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375405) (lf 8559955859918876213260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 7453277327278972731424) (lf 9463472261)) (node (lf 3288670217) (lf 136353804124246) (lf 3288670217) (lf 3288670217)) (node (lf 1827023) (lf 7822338320538517733428) (lf 1827023) (lf 1827023)) (node (lf 8855504637150434525356) (lf 9372063008604333998182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81605370723245044590002182) (lf 92368305455144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 7822338307344378200092) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 1080969471201968192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 1130534358689366042) (lf 2023603) (lf 2023603))) (node (node (lf 1252017190627065862) (lf 136348770959450) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1405189058732654632) (lf 9371783751342576058408) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1843297) (lf 1035951066443415624) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 8559955857719852957704) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 123157382692916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276964839556) (lf 8486340038001930223660) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870067985174806694) (lf 8855473099850629562452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 7453250294686092181516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 12080701492) (lf 7453376409769309945894) (lf 1368199)) (node (lf 32438747504683) (lf 128658162139236) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159128408208) (lf 1035926877187555380) (lf 123159128408208) (lf 123159128408208)) (node (lf 110621361574202983892762670) (lf 1130522262853320712) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 98965106933812) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 8265105201110486532124) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930391) (lf 963875879414054976) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 1130522264866586662) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532079) (lf 1026913080728682536) (lf 1532079) (lf 1532079)) (node (lf 15504007363) (lf 1117024657037197384) (lf 15504007363) (lf 15504007363)) (node (lf 3260687) (lf 7969759126551875895304) (lf 3260687) (lf 3260687))) (node (node (lf 1400995) (lf 136351925076026) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442438) (lf 1144008871808401452) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738601) (lf 8855446079352376918102) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 7231817312605183361044) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 8191075027137100775446) (lf 286731)) (node (lf 12148121733) (lf 15435874376) (lf 12148121733) (lf 12148121733)) (node (lf 113813212455107) (lf 8486511174787770613804) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465768) (lf 1144039658134208602) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1269899) (lf 15436177510) (lf 8191327239711350259754) (lf 1269899)) (node (lf 164929965760554) (lf 8486258964412544385052) (lf 164929965760554) (lf 164929965760554)) (node (lf 119311307530437) (lf 954865381624414266) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762365821102) (lf 1130500273425743892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 139647305891912) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 8855491083462813499420) (lf 1482931) (lf 1482931)) (node (lf 696349) (lf 9150639008433912496192) (lf 696349) (lf 696349)) (node (lf 1121531563521933528) (lf 1130512371275055172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 720662262378037388) (lf 117659019165736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 963862685274521640) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 9150593979034708475980) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293473) (lf 8781695088973470040072) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3457393) (lf 7305793443383040573466) (lf 1335435)) (node (lf 11745435815) (lf 125358553464916) (lf 11745435815) (lf 11745435815)) (node (lf 15906480269) (lf 7822284277342989189172) (lf 15906480269) (lf 15906480269)) (node (lf 9224435015574619766954) (lf 9371999954911015813216) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046280383705464964) (lf 1008892087766876188) (lf 8560199086184591867974) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8633913981795782049820) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 8855491099955487916090) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145137) (lf 1130534358420930582) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108525670547) (lf 1080981567642140758) (lf 117108525670547) (lf 117108525670547)) (node (lf 12013854871) (lf 7822230227550390878248) (lf 12013854871) (lf 12013854871)) (node (lf 105785658223678075989245982) (lf 1117009263874179144) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17114718431) (lf 1130534362850115672) (lf 17114718431) (lf 17114718431))) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 8486529186987256873000) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1117009263874228308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522861) (lf 7231817308207136849932) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 8560181050895361425440) (lf 10000375941)) (node (lf 11879653543) (lf 15435874394) (lf 11879653543) (lf 11879653543)) (node (lf 16040714443) (lf 8633995059783214399540) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 1130480481410842632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 1035920280117379083) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 8412634117704157593628) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 918839883140268096) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 1130512368859136032) (lf 1859795) (lf 1859795))) (node (node (lf 10256777031044682629126) (lf 1080989264223535204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 172627285327898) (lf 7896071247040891846696) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101321377) (lf 1144037459110920264) (lf 15101321377) (lf 15101321377)) (node (lf 3227913) (lf 5903651732698609958920) (lf 3227913) (lf 3227913))) (node (node (lf 106113677893777) (lf 131953475846196) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 7896071249239915102252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 9150639019429028773972) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 12886040640) (lf 8781559997477323096102) (lf 9740061023700435124228)) (node (lf 58827831861283) (lf 128658296356966) (lf 58827831861283) (lf 58827831861283)) (node (lf 131956429389968) (lf 1144013269855060020) (lf 131956429389968) (lf 131956429389968)) (node (lf 132507192090799) (lf 1103463281961631756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 102263910105146) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833321) (lf 1026906483659063324) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570708) (lf 9150548936441364922432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130791) (lf 1130500274902138922) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 117658213859356) (lf 102814874558611) (lf 102814874558611)) (node (lf 2089119) (lf 1116985074618269736) (lf 2089119) (lf 2089119)) (node (lf 8634112179769926238370) (lf 8412670172889455689804) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195157) (lf 7969786148149640167432) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 116561118134336) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 8412670155297269645356) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 8855473100950141190230) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 6272613642368306118676) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7453277321781414592534) (lf 548899)) (node (lf 810742502202294404) (lf 17046683720) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 927853687049044106) (lf 8855473077860397006892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545429098570) (lf 1144040757645852762) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 16107233392) (lf 7969885249331675054128) (lf 42334217805837)) (node (lf 97318390292621) (lf 7527046286976412385308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 1008908577555562554) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 62129856913457) (lf 1103509461987557396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1117004867103031372) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 6862963506918730334248) (lf 1532083) (lf 1532083)) (node (lf 53332690034775) (lf 9372062987713613070400) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 87971467526284) (lf 126455112319016) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 9150548923247225389096) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 9372026965513663807564) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3473779) (lf 8560181047596826542106) (lf 1597603)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214727) (lf 918833285130944564) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 9150621013826612281444) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 1080949681804935196) (lf 8560289168072744091736) (lf 253969)) (node (lf 11879702699) (lf 864776896402423836) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 918839882200711232) (lf 135804250415255) (lf 135804250415255)) (node (lf 1666396739890462770) (lf 1130500273828397082) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136348821) (lf 125353654517850) (lf 117110136348821) (lf 117110136348821)) (node (lf 135251876954262) (lf 8633886966795087544360) (lf 135251876954262) (lf 135251876954262)) (node (lf 140202833862863) (lf 1117010363385823304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 139649520484396) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 9150620980841263448104) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 8634085149367948017748) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260721) (lf 6272613637970259607564) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 8191327234213792120864) (lf 13221666949)) (node (lf 128104984289447) (lf 17046683738) (lf 128104984289447) (lf 128104984289447)) (node (lf 15101190349) (lf 8265096207105371308084) (lf 15101190349) (lf 15101190349)) (node (lf 69826438324303) (lf 1130491476527284232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 9371864809538799108124) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 7896161332227578953792) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040053) (lf 1130531060557086752) (lf 2040053) (lf 2040053))) (node (node (lf 963857191810515078) (lf 1080992562758418538) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126002723126591642) (lf 8855301938875533361192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 1117018059967332424) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 8560009900915381501960) (lf 3178765) (lf 3178765))) (node (node (lf 864779649745649808) (lf 12482838586) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 9371810775139363586092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 9372062998708729348180) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 8560181039900245147660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083120300038) (lf 14228185172) (lf 7453277332776530870314) (lf 9740205152083120300038)) (node (lf 90068884532267569981440010) (lf 131957099724906) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 9150593965840568942644) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 1130491476795719692) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715085) (lf 105562176700480) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607913) (lf 1116978477548650524) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087627) (lf 1053947873035239488) (lf 6376087627) (lf 6376087627)) (node (lf 17114783959) (lf 1130514568553513002) (lf 17114783959) (lf 17114783959))) (node (node (lf 837755303000948874) (lf 126454307012636) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 175926222913568) (lf 8265060171711282511912) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603338648727339076) (lf 9371900864724097204300) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227927) (lf 7969876220142187741192) (lf 3227927) (lf 3227927))) (node (node (lf 11611218083) (lf 125357211287616) (lf 11611218083) (lf 11611218083)) (node (lf 57730333745221) (lf 9150539918246993887276) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608659625) (lf 9372026971011221946454) (lf 128108608659625) (lf 128108608659625)) (node (lf 3424599) (lf 7969714097152671875092) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 6272613645666841002010) (lf 1204357)) (node (lf 1026919682631024772) (lf 123158993305676) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1053955576127045770) (lf 9150638997438796218412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407546245347) (lf 1117024657037197402) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 95118293082253) (lf 17046757502) (lf 8191327243009885143088) (lf 95118293082253)) (node (lf 11879686285) (lf 9150359765465805717532) (lf 11879686285) (lf 11879686285)) (node (lf 1098997070629994644) (lf 1080966172667232314) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 202317723664432) (lf 1130496975025029142) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 12013756563) (lf 1008922874092453972) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 774711500924616744) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701855) (lf 1035940071326974024) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 1130522267282505802) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 1053934678895706152) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777123) (lf 8634040113371674230868) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 8560262112390119358490) (lf 1409359877)) (node (lf 57727649128487) (lf 125358687682646) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 1035926877187407924) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 8855491124144743727206) (lf 16175177901) (lf 16175177901))) (node (node (lf 253959) (lf 774711497837576203) (lf 253959) (lf 253959)) (node (lf 11745452199) (lf 954848888547246108) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 1008911876090298432) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 128652189450330) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705065) (lf 837761895707918376) (lf 8120705065) (lf 8120705065)) (node (lf 1144037465621446814) (lf 128649974726728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3318163) (lf 7453115184498247565320) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 112162266251316) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 9372062974519473537064) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 8855464092651374805076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473717) (lf 7969714092754625363980) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 11275395112) (lf 8560054953404329705510) (lf 319495)) (node (lf 15637749897) (lf 131956428636256) (lf 15637749897) (lf 15637749897)) (node (lf 15101173905) (lf 8855401024664405458996) (lf 15101173905) (lf 15101173905)) (node (lf 110621361578709332567834670) (lf 1130511267736879112) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1433759) (lf 1144008872681259052) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 8412670146501176623132) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865737) (lf 8634031095177303195712) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 1130511269750145062) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 92369446043676) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114341563) (lf 954855485617012776) (lf 17114341563) (lf 17114341563)) (node (lf 15772459235) (lf 1117019159478976584) (lf 15772459235) (lf 15772459235)) (node (lf 3293453) (lf 8560036922513145774088) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453062800) (lf 123157785346106) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023109831) (lf 1008900880974020652) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1080981565830021206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 8560199054298754662412) (lf 3293511) (lf 3293511)))) (node (node (node (lf 756683911430455428) (lf 1106010) (lf 7453376411968333201450) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 139654083887216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134419) (lf 9150666023434607001652) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 1130512367516958732) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 9328869448) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320616) (lf 8855446047466539712540) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794715) (lf 8855446067257749012544) (lf 794715) (lf 794715)) (node (lf 2023639) (lf 1130534359763107882) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 139648446742556) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 7896161319033439420456) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 1035940071327088716) (lf 15906676963) (lf 15906676963)) (node (lf 3162395) (lf 7969885227341442498568) (lf 3162395) (lf 3162395))) (node (node (lf 15369347235) (lf 136352327729216) (lf 15369347235) (lf 15369347235)) (node (lf 12101532526851584983048) (lf 8486466138791496826924) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136905372803301) (lf 1053965465221333082) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277151) (lf 8560054943508725055508) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 8560262109091584475156) (lf 548869)) (node (lf 12148088965) (lf 737352) (lf 12148088965) (lf 12148088965)) (node (lf 99740291179273090748661770) (lf 1053936877918961708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063144) (lf 1053967664244621402) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 352267) (lf 15301959780) (lf 8191264189316566958122) (lf 352267)) (node (lf 8633913991695749628042) (lf 7822176177757792567324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972254741) (lf 9371810782835944980538) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017742) (lf 1130485979774369812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 131950724382792) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8634112140179386712092) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 8855473088855513284672) (lf 794701) (lf 794701)) (node (lf 1121531563521933528) (lf 1130525564072607792) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521223397517) (lf 11274879016) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 8855392010868080934952) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 8486511192379956658252) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211553) (lf 8781559980984648679432) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3375473) (lf 7453232287984164061210) (lf 1335431)) (node (lf 10847144907794660253702) (lf 117661971955796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980237) (lf 837768492777685044) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234498250) (lf 8855473106447699329120) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552966797) (lf 85771235688476) (lf 8560199085085080240196) (lf 112711552966797)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 8855473085556978401338) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177961) (lf 1130514567211335702) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931262867980292) (lf 1144030862645379156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751380) (lf 9150359772062875484200) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825364418591) (lf 1035944469373550664) (lf 69825364418591) (lf 69825364418591)) (node (lf 210015244632158) (lf 1130525566756962392) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10805829783) (lf 116559775957036) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692805) (lf 8855446054063609479208) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407277777063) (lf 1035944469373599828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391789) (lf 8781316788803793485836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 7453367399271520305184) (lf 10000343173)) (node (lf 7046832169) (lf 139652339056726) (lf 7046832169) (lf 7046832169)) (node (lf 1958095) (lf 7896125296833490157620) (lf 1958095) (lf 1958095)) (node (lf 1957999) (lf 9150666053121420951658) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 918826692289069096) (lf 1187979) (lf 1187979)) (node (lf 1958063) (lf 7896125283639350624284) (lf 1958063) (lf 1958063)) (node (lf 9076770979996205891734) (lf 1116998268757803072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056419) (lf 1130494776672829472) (lf 2056419) (lf 2056419))) (node (node (lf 10256777031044682629126) (lf 139647305891930) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 864783492264230952) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 1053965465221333064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 5682272789415183171592) (lf 3383707) (lf 3383707))) (node (node (lf 106113677910173) (lf 125356405981236) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9150621005030519259220) (lf 1908841) (lf 1908841)) (node (lf 3309881) (lf 8560054939110678544396) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 12080734260) (lf 7969885243834116915238) (lf 1630343)) (node (lf 58827026571307) (lf 131956697071716) (lf 58827026571307) (lf 58827026571307)) (node (lf 131955221430416) (lf 1053941275965472820) (lf 131955221430416) (lf 131955221430416)) (node (lf 132507192090855) (lf 1130525561388253192) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 98965375369268) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 8855401011470265925660) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 8265105220901695832128) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523800663) (lf 1130525563401519142) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 10469572636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532063) (lf 1035920280117641256) (lf 1532063) (lf 1532063)) (node (lf 15504007331) (lf 1144046255204073544) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 8560054936911655288840) (lf 3293455) (lf 3293455))) (node (node (lf 1466531) (lf 139650460008506) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 918828888023990316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139051561) (lf 9150593984532266614870) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244363) (lf 7305604288900155785236) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 7453232285785140805654) (lf 548875)) (node (lf 15369412781) (lf 15704342600) (lf 15369412781) (lf 15369412781)) (node (lf 129206509478091) (lf 8855446056262632734764) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621449384) (lf 1053968763756265562) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1400971) (lf 15704580202) (lf 8560262121186212380714) (lf 1400971)) (node (lf 164929764409356) (lf 9150341751067296202780) (lf 164929764409356) (lf 164929764409356)) (node (lf 119311307530389) (lf 8265096210403906191418) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762097385646) (lf 1103492969312894996) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10134659219) (lf 954875280517398604) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 9150638988642703196188) (lf 12550840499) (lf 12550840499)) (node (lf 630813) (lf 9371999937318829768768) (lf 630813) (lf 630813)) (node (lf 136905574121688) (lf 1130514570298343492) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 87971467575444) (lf 11275026472) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 8265105207707556298792) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 9371954907919625748556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7453367395972985421850) (lf 1597579)) (node (lf 15503532199) (lf 126458065109076) (lf 15503532199) (lf 15503532199)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444022773874507946) (lf 9372026976508780085344) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 8191327255104513048646) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 9150422815860589019164) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 9371999934020294885434) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 1130491477735243802) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283283) (lf 1117010364661170262) (lf 117110136283283) (lf 117110136283283)) (node (lf 1368215) (lf 810740297943646248) (lf 1368215) (lf 1368215)) (node (lf 123710025162959) (lf 117653784674376) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443678942) (lf 1130531064717836382) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302683) (lf 126455380754476) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 8855464068462118993960) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1144030862041104468) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3408255) (lf 8191264183819008819232) (lf 1155205)) (node (lf 11342766217) (lf 15704342618) (lf 11342766217) (lf 11342766217)) (node (lf 14966972615) (lf 9150503893848021368884) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 1130484879457419272) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 1053934681110429736) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 8633995046589074866204) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 8265060184905422045248) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859763) (lf 1103492970118201376) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 1053968763756265479) (lf 10671546515) (lf 10671546515)) (node (lf 12550824107) (lf 8265006128515753967656) (lf 12550824107) (lf 12550824107)) (node (lf 15101272225) (lf 1035953265466703944) (lf 15101272225) (lf 15101272225)) (node (lf 3260681) (lf 7305604282303086018568) (lf 3260681) (lf 3260681))) (node (node (lf 123705863938193) (lf 136351522422836) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 864785692495446060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 9371999948313946046548) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 8781532961585907662860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 1105992) (lf 8191327237512327004198) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 131956831289446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 8412724202890844700724) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 1130484879725854732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 102263910252602) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1035913683048022044) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006221012) (lf 9371909865326282195008) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712130775) (lf 1130511270018580522) (lf 16712130775) (lf 16712130775))) (node (node (lf 6862900449933387776138) (lf 10469720092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019870952046750) (lf 1144006672785145896) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1876069) (lf 8486457149184428113996) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 8560081958509419560968) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 117660629778496) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 8486457131592242069548) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 9150621006130030886998) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473749) (lf 7231844334202947633172) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 1026919682631073954) (lf 116561923440716) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 8634004080183119200394) (lf 9150620983040286703660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 1080992560946430042) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 16107266160) (lf 7969903263730184568880) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 7895981168451274506268) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109332) (lf 1026922976333479994) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 202317723713640) (lf 1130534358286712852) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10403111059) (lf 963886877818667092) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 954875276826345544) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429))) (node (node (lf 1302559) (lf 128654135607336) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 9371909852132142661672) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 963886874530332756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7969903251635556663322) (lf 7158066364012550996100)) (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 954862082686779444) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 9150639028225121796196) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 1116978478823964700) (lf 8781650096957661364312) (lf 385041)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 954868679756546112) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 1130511268944838682) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 126452897726554) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510377) (lf 8855247895680004816936) (lf 4362510377) (lf 4362510377)) (node (lf 140202699579599) (lf 1144031961552699464) (lf 140202699579599) (lf 140202699579599)) (node (lf 3252619) (lf 5534653800828964536328) (lf 3252619) (lf 3252619))) (node (node (lf 1826975) (lf 102266661453876) (lf 1826975) (lf 1826975)) (node (lf 125907840311429) (lf 8855491090059883266088) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 8855446078252865290324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 7231844329804901122060) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 1105931) (lf 8560262115688654241824) (lf 1613957)) (node (lf 128104447402121) (lf 125359358771296) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174932173) (lf 8412670159695316156468) (lf 16174932173) (lf 16174932173)) (node (lf 69826438324271) (lf 1130494775062216712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 7896161312436369653788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 954868680159297600) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 1130534359092019232) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 1117021359509012586) (lf 1269787) (lf 1269787)) (node (lf 1581243) (lf 9150449844055423057960) (lf 1581243) (lf 1581243)) (node (lf 7181475939) (lf 1144039658134208584) (lf 7181475939) (lf 7181475939)) (node (lf 3195149) (lf 6272640657369000624136) (lf 3195149) (lf 3195149))) (node (node (lf 1008894837821505680) (lf 116560715481146) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118211393151171) (lf 918828887084433452) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 1008923970718351446) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211591) (lf 8781541968785162420236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92918464454789) (lf 14228217940) (lf 7453367404769078444074) (lf 92918464454789)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 9371954894725486215220) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 1130494775330652172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456909) (lf 105562445135936) (lf 11879456909) (lf 11879456909)) (node (lf 132503030800529) (lf 1144000075715526684) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087579) (lf 1080969471202115648) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 1130522265135022122) (lf 2089207) (lf 2089207))) (node (node (lf 837756402512576650) (lf 128653330300956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953460897) (lf 8412634124301227360296) (lf 12953460897) (lf 12953460897)) (node (lf 195719848542276) (lf 8855401037858544992332) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277079) (lf 8560172030501967134728) (lf 3277079) (lf 3277079))) (node (node (lf 12148088995) (lf 126456722931776) (lf 12148088995) (lf 12148088995)) (node (lf 48933166948361) (lf 9371900847131911159852) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803303) (lf 9372062999808240975958) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490135) (lf 7453232284685629177876) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 7231844337501482516506) (lf 1335429)) (node (lf 1026919682631073924) (lf 126457528238156) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1679437) (lf 9371999926323713490988) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 1144046255204073562) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 17046790270) (lf 8560262124484747264048) (lf 112710479126669)) (node (lf 15906250925) (lf 7527082315773431414812) (lf 15906250925) (lf 15906250925)) (node (lf 1761367) (lf 1116994970223067194) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 1130500273559961622) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 1026937272601968724) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 1117004865827602504) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826975227999) (lf 1103503968053215306) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 1080956277062582312) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608643271) (lf 8855401042256591503444) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 8781695098869074690074) (lf 4630585349)) (node (lf 2751782921) (lf 126458199326806) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 1080962874132201524) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 9150639029324633423974) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 774711504212951080) (lf 385055) (lf 385055)) (node (lf 1433771) (lf 1035913683047874588) (lf 1433771) (lf 1433771)) (node (lf 135804653068439) (lf 1026926274868215872) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056439) (lf 1130522264061280282) (lf 2056439) (lf 2056439))) (node (node (lf 954862087049461892) (lf 131950455947354) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 171528109326376) (lf 8264979106917989695528) (lf 171528109326376) (lf 171528109326376)) (node (lf 1144037465621381278) (lf 131948912263240) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 5682263782215928414216) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 116560312827956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026932878448541828) (lf 810742495758942252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 9150611997831264501844) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178809) (lf 8560009903114404757516) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 11275427880) (lf 7453277330577507614758) (lf 581639)) (node (lf 128104984289417) (lf 136354475212896) (lf 128104984289417) (lf 128104984289417)) (node (lf 16174915729) (lf 9371909858729212428340) (lf 16174915729) (lf 16174915729)) (node (lf 110620845065368920025317422) (lf 1130512367248523272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 864790093830291508) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 8855392004271011168284) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769417) (lf 8855392024062220468288) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 1130512369261789222) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 94568469331996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581231) (lf 963862685005971496) (lf 1581231) (lf 1581231)) (node (lf 15369789635) (lf 1144040757645852744) (lf 15369789635) (lf 15369789635)) (node (lf 3162383) (lf 8781397851398063046664) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 1035922479140896812) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227529) (lf 1117010363385856086) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 8191327223218675843084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92368171745412) (lf 1138778) (lf 7969885246033140170794) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 139654620758136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 963886882651390098) (lf 9372062981116543303732) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140203773485263) (lf 1103492968776024076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187977) (lf 125353654517832) (lf 1187977) (lf 1187977)) (node (lf 8855234388183685070992) (lf 9150593952646429409308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 745557) (lf 9150593972437638709312) (lf 745557) (lf 745557)) (node (lf 2039929) (lf 1130511270421233712) (lf 2039929) (lf 2039929))) (node (node (lf 2214830107) (lf 94569274638376) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 954855486019764264) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 1053954470105006156) (lf 15369789637) (lf 15369789637)) (node (lf 3195163) (lf 8191246156226359771144) (lf 3195163) (lf 3195163))) (node (node (lf 15369412771) (lf 139650862661696) (lf 15369412771) (lf 15369412771)) (node (lf 12101532535098123534344) (lf 9150548925446248644652) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 132506789388457) (lf 1080987063388209242) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p39795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d479291270832132454b84270321463e16183349033212440c518b803a00c410c51898f2e031439e8766a2e31c548c4421f857e0a0a05ec7150e2202f405f8197231a3b5c8cc8ec5033e3ab410f918f232e0dbc3d7832f06ee1cc47758f0b0f1e088c8ca918b03be3bf445f913a843f463476b91991d8a067c756806300fe08dc10f832f1dd608fc735805322e1087e11b86cb0d720c9c10bc217003e087a8ccd18d1dae065c05d80b500fe1c54046817302ee06140bc8187003a00c474b8e850082025c3ab87350f62465c11b8218a32f463476b8197017e02d438a8711231e0dbc1b8837705ae3c2a8c6c1970e2a06640cd8ec51d5a02348c4518b8e2a065c3888237231e0dbc1648379231a03548c584451e61465605f80bd23270784111518d8e22463476281a12323436c798518d832e1c44046918d231614fc798518f832e02fc05e80bb0e2a1c4406980e105860afc8c58eeb1dfa3cc40f08543093e088c3c887950e6a1ce43ce877704de463c7628177020e045c0a48eaca31f057c4d5518d8e2a05cc0bb81d1022e3b5c0cd8eaca3171c540d181a11d5a3b148c4c11702ed461e16b9185818a45fe3d7917d908a1d7a3dac7150e2203c416b87af0f6a1cc439c875f0f1603144098f310a7e15140e18179226a05cc762513582f205ec0be8e971d0a2f8602680a890271c4c21d84371e36449c792407f80fe20b44098e6b109701848be482d8d7e1ae43008708902701fc35f86b90e1201fc38885c70bfa17cc4098b25165244d45904813847e3bac3a2c065058645923a1c8530d321c1e3a2882c80ff212c3838711184a1c4c60e807f1cd645fc59391850be2305c2ac86e517c2204c3a188510e452f862e38be10b35461659382451e16460e15c9181820a0bfa8bfc5c70bfe17d46108c17226b1b9489a872280ff236c024807f04be3c2c87a8ed706f20dcc5e947078b8e1c1c2658bd722ed45f6024807ea2f7033407e917986f20dba8bbc711136945d6024807c97c308ec3568f0a97b703cc03d4bd78dbe1c8c4d2d0c30e05212e38b87130d8e1ae42c389a51096435c5ed8be11e4a100c5eb83b309fe2f62425cf330bae17a42f780570e2e45d473590dd21d2212c3578c14a2eb3ccc1f98f1b21be212c4bf49a58d8e1ae438b858700ae3ccc5f189a5164e43741258e6a934b212c4d24f2da1d23c2a4d2cc171e661c5c2e98c210d5e437c12c8f1b07e639aa425c6c70d7e4582383c7170d8e1afc35c8f2d134a212c2c387071e66015c5f183ef07f63c6c73590df21ba458611785bc909726943899161109630728b9c02117ff00d410a484b8b8e2694796871117c630944258c210bfe17c460b86e50ab22ffc4288743102616641f883e91cd63c4c8b7c04b21b92ffe38887231849212e4d28c090e2230942e386c90d7e1a5c4138747102e212c39387230a26147c3588bff0c2a131427d81b302a2459e8b68ec4934b459c0d989a51e5a26a426b89a2934b3cb438986c90d7e05448b78f1b098626947928091089610741c48f1307d2268a8b8c0fb00f1269679689ab0e2626c44d1840309ba0fa44d289a707663c4a8b7d16d1d8a1c4c89384bd1e4a3cc427d89aaa2db1c548b5c08d02ed459e8b1832f0586459a8b4c6c90d7e0f841f1844f0989459e79687011e66094479687011e663ab436486bf22ce131c78d84a31351459e03285ab22cb078c11a51638d961afc19a51618d7e1ae4385515f8e2a1c4c38882c70d22037c1b7515d8e2e1c4c388835f05ea1abc223869083df1b64271870a83db07b40f786d2a2b71b6438d51598dc2175c38151578dbe1c923ddc8490f75454e36d9152a2ab1ba41e584a6a2a70c3419351518de2452a8a7d109006d45360278218a2971b543855149888a1ab4071810306f1451e36a85f70dda1c223f9c84d0fe5451617c82e701c5450e01880330ad9450604f81cf032144fe0e6809f032144f636386bb0e3544ee15f827ca2730af414051378e4244d634b846d90962134413446388c6033c23651338dae1252898c01d00660ef2897c355225b023c0f282bf050112de25e84b7024144ae030825d00fd44a619281130271438e1c790e2a24f0244224838f083944960878138a24704e4018821aa2430b6c88fc78f223b21143d743558e2a0d5288dc44f036a12f429d51198e221c6a88bc0cf01be075a88ac06707c21be41ef51138fb644464108776a21f0f84886c59f0b521b4a885c0d501b600da884c1e703d21b4a883c06708920f7a882c44b0839440e07d81a703a9440622980e2a1ff045423f50fd8d821b3426250fb888a43e60d5853aa1ef03ec0d381d6a1eb03ec879c06100f543c638890db21c10776087813a83b3077406581d88e1f1b5438750ef8daa1bac38550ed8a9a43ae222846aa1d3018407e825900f9439e030825d00f9439615d868ea1c702442248414a1c3398c27d8e66a1af02441c490d6a1bf110c29ec067070e0f8229cc53d01be14e286ec06101fe01f286dc1ab0a9a111429f50d980c203fc03d50d7884a110420a50d588860f7a869c21303fe00da868c2c10505433e0f5827ca19b20f4865c84910094326321871aa18f1b44361822f0669431608a811f031d430e41d90c1909a212a85fc47708f200da85ec2cf0d3932e665c84d509ae32f265cccb909be339a85dc2cf0519) (ReplayFast.packedGroup 6 0x46ee062876323731cdc3c99192a36b06cc8b1517b89860552756c2ab04d70174133d17b018901fe133819704d601fc14c8efd010e0a7478582a9036e3cc440981b31d5a016c0d48ed701e203143b187370eea06bc7629177821a05123b6c76d0f1d3bae0cf814484cf09ac03f829d1e1646d4735805922ee3b5c14c8efd0552099c14487150e2246ec1b782c31dd608ec8c9878f0e6246e28ddc26b22ee3b5c0c38ec500fe0a7478591b51cd603bc02c82991dfa0aa4043808b04ce0a241b8835f234609148dc80e30e6210cc3c791872326067c775832f1d59061e0c391a8a373091407780590e921ebc16b837103aa062c74b91b7807a01b28dac26b009e0184133807aa2ef45dc06c82c31dd646d48db8e6aa36b45dc1618eeb04d601fc14e8f0b04760a6477e81e100ba03c41548289236946de135807f05323bf40f0805d053a3c2c07882a9009e099c1448079046e46d61b991ab85ae447c111518d908a1e3a8bbc1b904d601fc14e87150e2245e2742c06100f109ae742807f233e44d476b80e9010646ac77e91b5036e06cc0d78f311d5a3b140c8817d021a016c409918d0e261c448bb80c5028a1dc43b987310e6a1e143bf81c102ca058c28b826b162146d603f919f226a3b5c15c8e8505121c54388836f06e246d40bc817d23523b128dac0e9231a020c0df87870e6a1d5c04b8039007643a473551ad908e1dfa8d5c07f0526467e38b87150e260a948c8c08f057e1fa2133c07f0e2e1c543898711018e032c066836f05de099c15287e983ca0a1a133c07f0e2a032c38880cd06de0bbc07a837880ff09fc77e807f04ce44d4785828b1d0a03d413f8efd04ce44d4785807f05163a14045804f0152061c762817900fe09fc77e8267226a3c2c1458e850116013c05480ad0e221fa42138f2509f64642789c8450fa91fa6785828b1d0a1fa42138f248fd33c2c1458e8503163a5c0858087083e1c4486d842b1e623c4c40981a10fd144d60d487150e220ae41bb836e914b1104071426780fe09fc77e80871dae463445280cb01a206dc0d981af1e623ab47628813226a043413380e901da3a147358045015a107c213842b1e4a3c4c27d87e986fe0594202878310421fa2133c10d00b6021c38a87130e2245dc062826504ce32bc0b18c9b0efa145c3988785038145de086805b22ed466604382a906e603c48d648a59dae1c5438888a502f246ac8d483791d8a0dbc0669134a2f746643b351678e2a1c448bd48a584fe3bf48b3832f1dd60abc0f0805d1dae463438a8711114a0334072836f06e20de40df80fd0f0a39ac398823f0f1e088a452c27f1dfa01fc4529167065e3bac15781e100ba3b5c8c691a3010e467c8d991b105723c2a452c7150e26022c0468191116609a445251b380ba08e41b98223037e1e3c4228784a3631c54388836f01c60dc48d7c433235b06fc062917d0f09467e76b91a301d203b48cf51679dae46348d187150e221b2c35f8ead00b60cd4161836f06e20de48b381450ee21cc43c291ab037e039407480ed1d0a39ac129804500f946ae0bc91a91d8a44d40be80f71d0946a638a91a7811a05ca89ad13502fa022c74251a38d961afc03180650669465608680c522ef1d7c3b087630e621cd439b87850efe1dd40e081650a2a051a796c1af22d92a5e3bb88210f29228e0a2806d0f6b1dc43b6c8450e9102f6423876c80ff02f411b807f0d961ae43da832700a608640f18eeb047208fc7968e6a8f6b08dc10b40bd935609fc77e80bd22ed0b66426883084ff1c54389821f811e087a05ec2d906e209fc54b80bd0e22021c8ca8f311146033406980e1054e0b0c15c8eeb1e1601743da48a386e2018c4bf832f1dd601740f082af04461e3c39887af11463c2c8d182d691470bcc1bb88a3234b111407148a39dae022c0468e8503223b140be88a2a32b021c16c837104fe018c54b80bd102646541978eeb00ba078415782230f261cdc3b180c501ca468c1bb8ed701d23a14045917101c63b1422084fb1e49468e07280631e1603ac077919f9d0a39ac8cec04500f54656409871301a6038415382c3057245c47758f0b1d8a01748c384fb2329466e213841885b309fc54b80bd0e2a1c4c388836f065e034c07082a705720afc77591711e163bf402e81e104463b14043878f0f261cc439b87af0ec60b64798881309f603148cacf2501d610642138e8485b33bac38886c70d7e144c2a184bd1e36171416c837323390b665e882d90dca163c89b427f952e02f438a87111d5a4654798827f06de038415f85431dfa127c8cd9167820e04348b3427fa32a3cc4756805b152e02f4388837104fe033406980e1054e0ae415f8f0b1dfa021c3dac7b5233b436c76b427f9d5a2a5c4bf80bd00fe1c5438986cb0d7e0cd4115827f1dfa4674762810d233e4682882c0912209467e3b887310eaa021c8cf803900a6013c1278e971d0a39ac0738181012d468602d8144a33f1dc439887bf043a0dc418f833ea33b1c5436586b9011a05dc00e919ca32b2a5c03f87150d961ae48ca84fb1d8a02340bb801d0062467608883270439466e02d87150e220dbc15382c3029a3bac3bc81e12333088c8cbc73d0f2d465654b87150e263c9404884f71d8a05dc019844108392a5e38986c90d7e032c06880df036e06cc0d781a91e623b1476b851f09f6)) (q (ReplayFast.packedGroup 6 0x470e74f82b1010e08dc783843f1a26093c72d4d1380b600ec073917c976f011c87a4b91a33e09fc16187150e220de41b7832f036e06bc5c88bb71cf52e460c882b1010e08dc8e6828b01d647ec5c8843f00b603143b187370eea470a004c087051603ac0044a9180f21ce48cf827f00fe3bb473c8d131522020c15691f9065e3a748f6824f1cb1344e39c919f04fe39e403f8711065e2a4474e81a31a2501e639c919f04fe01fc03c8eed1cf20ab404180eb152206a41978e9d16a647e48e58e8d23ad472e02d91caa3f31c4421f8d13a1b63be25a9c107021a3cb47594a919dda03ac04182ad05861c5438883791d920dbc1978197036e06bc74e8ef916a63aca03cc07f0e72467c16187150e22021c1588d1300f20de41b7832f032e06dc0d78191239a0a2c8fd843f01d60a2c8fc8e9b1d320dcc54851fb9da63b045c98a9182fa2a428fcc05b0562021c06287630e6e1dd40a291c3021a3b028e1c05b0e2605140a58011021a12948e191f79d72449c75e51cd9cea39c474191cd1ce501e6689807f0562021c39c919f04fe0b0c38a871103520dbc19780791ce21c4486d8e83087e068c8f6884b1c9947b602d80ef048a47a6062875f0ec61cc439b87490eea45d60368003028945260d18b25a1b63a0a03cc3710562021c03287170e261c4414580eb00f245d445f8b23163a2ca48f4864b0a462c9475491490d5d45d603291e301f645d28f4c7130e222c8c59488bb0caa461a03cc0eb0516021c03291e902ae47dc122810305161c4c8f680e30036024446b861300f2398a8f6d175088647b28f4c0eb00ca3a348fb82451ca603ec02491e8a3ef0dc438b87130e2222fc5918b290c96195459280090d5e452487351f5812e0b5c8f9c757108e1ec2689c07f0e72467c16180651cf62edc0d4832f1a263bfe38890da9d1b1b2c35c8e8c9a273a7c15880870d961ae4783843f1a263ad4746d16d2352061400e8031064e0852689c1a300b6043477f87751a261cdc0c087631d1a031407280e71cb647be02380789dff068c8d04d138ee61dd439a87370efe1d8c0b280c509f603947828c81812222925dbc2b1010e0b0c38a871106f23b2c1b780e9065e065c0db81af1d3e3c1c75a8b53887e05f48ca4739809e0b0c04591bf00fe1c5c8bc8739032e06dc0d981af03520de46408b53049e094411786af176e3a6c74f8eab06e61a545c64bb7976e10fc1bc91dd00b6344c7658eb51dda396c08682b101da472a689c05b23ba022c1568d1306e647bc5c682890d2a02a477d81792331344e02d8eaf1caa043407791ca9a1720e43ba4b8d8e261c445c64bb786f21c4c3888f071e5e2e4c34a8b8d9a26342c3288d0696a732041bc808b237e47740f1804f00ca1b2435f82351dfe0ab45db85ab09922d4c2f8821905122e4402d8b8d1da63c5c21e91ee971b10fc02d82ad23ba47bc7578ecd094a13dc5c651ef81e20dcc8c34b919d363aa40788373087e00225a9c6c90d7e13245a98b9117262e5c25283731d352e5e1b98ecc97270dcc7694b918e261c445c88b970c962e4a5dbc3790e2e1c4c36386bf0d5e16ec8938b5306e63b2476a8ed10d2a184c5db4b538e261c445a98b590c962d528f3c77510721d8a640c379011646fc0f1804f00ca08dc11a8eff23ce16ac03e86c90d7e132438a91e300b6091472a8e531cbe39647338373087a12946408ce502ba46628f3c23700fa476e12282471cd13bfe8ee8ecb1d6a3bb474f8f070562016c086843f028a1dd439b8763018a03b48f94739858645e40f1804f011646fc032807f0e2a1c441b780e306e20de41978433030e476c14491dd1dfe08dc11a858923ce47a48f78eed1d3e0ac402d810d23ea16ac03e8f011cb605143ba87770e6e1ce43b187db018a01ac1e7844107023c128fac2371e12092c8f9c07d1cb547be36386bf23de47c622185baa3df08dc03285ab00fa478c12291ed8e261b2435f8e5f1cb2110422290f11cc613247338613094a376a8f5c73d0f6d47a611b8eb5048a01f472951e7846e476403e91e3033e47961228e52a3c709147284eff8e223bfc8f0d0db21cf439c76081a31d31439e0cf81a11d513bfe21990e71d6a3a7c086844300b63c0477f824f04a2396c784858b07e605143b887770e621ce43a487db00e6477e00383ce9dff3c0402d81e300ca1b1c35f82350b7601f472d81450ee21cc43a487bf067e0c7c10d85831dfe00fc1f68072a1cf477421981e300ca1b1c35f800901de477c72c824f21ce110c2dd8234a3bf110c077871723be093c128822f1ca6397c3578e69088243c434a858b1c21477e07780650e2601f4729844121e2398c3098b9c80130ab438982d7230e1ebc004805b00be1cc474e8ea30f36449c13886131d4d477604280871d65476e0f1804f01161c5c36586c90d8e1ae405691d5064e048410a821d221609441d78586a3b33ad40cf8e9ea3af3acc0cf8e9ca3ab022c0c58be0a3a71f9420351d1908a1dc28cac05b232945f603680c522fa1d228e7c4a502994736086805b087e03c48e5c0c523931d8c8e3c7370eea05128e2c8210f05470e15880870e2610e43098c0704e21e7439a8761018a03c475784fb1da545e638a8711019603d48bc4b458e2a1c441348b450ca22d028e0c7130e222c8c5948651164146fe38a871303d60a1a8dec3712355) (q (ReplayFast.packedGroup 6 0x1ce403f8b25055a08dc07c919b243a23743858ee303c230543c887350f3a09c41378a9b161248841364a9b846e1c4434a864b1e46385412e815f1cc603bc756470b8e261c2a46ec717055a08dc38986930d5e0974136870b8c2613e4707426d9dc6398c60a80ef224106ee57780870012482435f86c70b8a06cc39c807f164a0ab411b87150e26467c385819117be2e4414580eb180a2f146098bdb153609b4070815d11ba3ac47578c0d03763ab25c8c0871cee39cc73a8c1501e206648c448dd8e2a1c4c46e8c05178a304c5c88a9b0c26116c0ae84191d792f7e3898711086610fc21e921d1cfa3c5c0488419051614fc22d8b908e1706cc592807f0e222f7c385843f087a436c78b4bdf8e72018c38886c90d7e039407780eb1c9a436c910807b21ee00742a7917a8e17467c57780870012482435f86c70b8a06cc39c807f164a0ab411b87150e221c2c06680cf06de2f6c0e9828b0a7e3bda385d19f15de002435f86c70b8a2c9411b870b00fd2e463898711182630643258b908e17021c90481b30e720ab438886c90d7e1ae486d8ef70516301460c8bdf17b6489c38584c3182e2ff428f84d71e4d3bde0438e771ce63a0c90a8c1497b70ab438a87130e2230145e28c131832192c6114aef8012482435f86c70b8a06cc39c807f164a0ab411b871117b6481c76c8eb31de2396421e80ef243639e401d921f07e20fb477b8eef21ae3bd4577810321b6489c90c8ef909f624e2577ce791d66477438981911d9205f49118b0708062bba913c1b30a9e0d7c0ed5223833205f406280990ebe21143aa521ba4462f6c9038e591de2022c90d83ed1dde03e421580510159488e5928bdb0012481c72c80ef00fe3bc421e8ed9241206cc39c82ad046e467c102808b2436013c1f883ed1dee3bbc07c842b24320f1405580e1092611942a7818ea40f1c54389808f057e0a0c903919e97b7018c38a87132446023c15f8283050e467c00f8bdaa447002435f86c70b8a06cc39c807f164a1c5c75980ff2442488c584825d0d5d489604580450151488e34a825d1df532ae38a87130e2232ac3258ca496131c547088ca702ba2c22910c06300f601140238192a43f00ec39e8071044a1d2400a87310faa0f3a8cdc4412335487621c843d1e291cf63c787970e621cf43a487dd23bd486e00492070116482403f8b25055a08dc76c8ef11cb210f407780f9243203848cd8ef507020f3c3ea87dd0e621cf43a4879700e20014112521983661ce475991dd00c6038c2229217844e3be490ac79303421cdc909c76301894846062875f0ec61cc439b87490fb2477e8ef8070a41f20e43ec4c2383661ce438a871106de0dc416e87af0e621d7c3c780c5044e308a906c53f0985482e3cb87ff0fb9482602e805f1dbd308e0af8eb0982b07841124b25801201fc60a8b2501ca4764031919d184547f6031807a98473b6c0d992071dda078439c8eb501ca02cc04582b3046e1c4472d80ed1d96436c783804f18461cd43c891fc9847022c8e1879d0fca308c8cd8f050c2613ec13884090512481620f80aca337022c389919aa40303948ffc061233947e61348ca6a3b300248b15171870212941ea4b25982a022c03f91c300123b6c159805d046e2c940cb81af1d6a02148ff4b25982a022c0048edb00fe48149038eed241203640708b2523b24802592c1e123860acc02e82370e261ce475a8b25044a16242cb8f01224e47e478280c50c261d8439a87e522063c1c27d840b06f60f82881c71122052c9639c8eb523860acc02e87110f261cdc3b180c522e20684592520980123b6c03f8c15240e3bb40f0808b240a470c159805d046e1c5438986cb0d8e1afc8d19179066a088c07187390f263ad439b8763018a0684783844f089617147808f050b2e184c652815f1c1d481e04587150e260afc14c8282a40b1c543898085010e3ad4776916d057e480e0188286a403470c159805d046e47fe06287630e6e1e4c8fec05d0e2a1c4c111919303be3bb415f8286a3b3022c8b891d923f7061c76551718332066c75a91711d3d47e638887391d6a06847839103897a150a60ac0091db6467c13f8eed03c239ec03f91c30566017411b82230f261cdc3b18c150106065c0d480c501d23b2a60acedb233e09fc77681e1056608dc02e82230f261cdc3b187910e6a1f9473d808323861b2c35f8c15018a03a476591030669470e3898439087a452678291271e01440e39c8eb500c6467c13f8eed1cf6020c38890db02063c1c21f80c501ce396c611910306be038c00d90f4a2071ce48818bb70325308e21f844108863c147808613070213ec2054c158e22458c39c8eb503420664592cf071523436c7654739811a45c203cc381080d002603f87150e220b0c39c919f00f22a44004819706de0cbc1178379164a3a7c0d190db1e0d2c961bc8371032e02d41588087046e01943888b250516237416b87af0f621cc439a879b0eae436c08190e701c646a40c2844102f2025c002804104e2184c7484b918e261c4460a8c2318352c961bc8711229239c2004c07f15220ac40438079046e1ce48cf827f0586019438a8711172206a41b7832f045e470c0048e71049e39348f6843f164900261b8828b001210cc46e91cd8206038a46ec7130e22237446b865111a9470e3888e7b21b6470a611c6511845) (ReplayFast.packedGroup 6 0x4572606c05b1df23bc45a981a3239d2ff6117915e97c3011c86e4427887610dc2134bdf81e648925edc1111e592f2606580d117c12c965928bc91cde05ec7394bc9830605f47444b259d163abc0c08e7495373b440cd8ea6837706ec74c81991d3524ee0cb8ec90332066c75987391d392016024912a8ff70b6c01d806c8fc31c4c77a91271de11d5e04782bf0e2a1c4c14381df1d591d360f0859704511d1e41c87928e7f1e2439ac8390e99164602e823b236d14763898439087a109e77191271dbd053602d80c523ce05321ffc84d0f910ff6081854f03b50b6e3898091224e10642138e7c85a303c40778e548377066c0cf8eae80874764903804281373b8c2cb8f14808706ec0d9873900fe2c94156823700121c4c8ee82d107fa14a41ff8ee30122164428e86492336110486b8e7708323b741458043083e0b6c8f9809a8e63211c3ab4595a30a0b6a28ec009164a164403f8713224e3b7c2c58ee90a3a16522c8c0eb0b21165603f80090e26449c76f843d24122c9415682370b2a0b6c3d787310fc2301c329d19b233d16561458591a33639da28ec7130e2219348cd919f1cee0a2c60f43ff80fe00240d9873903760ff429482d123ba2c9411b851d00fe165c0f0805d164a0ab411b8f150b220ffc03f8597164a08dc38a87110ca619448cd919f1cfa302c5e480eb02be3ab22c8c07f0b2e2c94145919b1cf914a63898eb11d7a165c8938eb887fb0b440d9873923ba06ec2c48b25046e002403f84390c260ff4758805d0b1a165c7618eb90a520a241458e7304ba013c72980ef0116018c07c844321be0f841f280ad1d6e0dec259841f007e3afc20383f70fda01c439f87528a53078402e859487fb01fc16881b303762c9400483fd0e72477430985291dce1c2c76f85910b16184c3a345298872162403182ad0e2e1c4c38886c90d72068427d8e1b0c9a385c35785ff1c0e34f42948edf0886437c1f28edd09660e9454d45298e2634f449d83810796102c3f287350ec21fec062852901ca03c407785451d8e395c91090f68fc31d7c3cd827302be031412e80ef1cad0ff603f82d10c2606ec2c9858d07fa1d1e27c87170e261c4470d864d1c2e1abc30185ff1c32381c2b991570e8343044014737a1e239522cac2ad046e0ffa241c57305b31ad416c880287fb06ec03f85970b1a164c2ca82d10c2610e40d9873923ba2c9415682370e2e1c543898711034213ec70d8c9b0c9a0d2470b86af0bfe381c69e873701de0ff21ffc2710f3a1cd43c8822287fb1c4c36486b90ae6200c40287470e8220c43f086b507fa0ffc241839b09962a6e24a8da88e6f01748dd42d183661ce48ee81bb00fe2c94156823700121c4c76c8eb300ba165c77891270e162a6c77a8ef90872068427d80c50ec21d8c39a87370efe1f943c982d104460a2438985971de2449c77a84390e22004400a8165081610140bc8651012a251c73c80f9178b013c05442d180ba10e415680c50ec21cd43f2875f0e621ebc75682db002a192420541bb83661ce403f8b25055a08dc00487130376449c38582d1240e3b6477c8eb31dea10fc5c8c089153601740d9870b242d2bbe0d082d585aa031254dc06301ca03bc0758e59233a39e216ac7630e6e1e4c11342d1836606ec385873900fe2c94156823700120b4428e8613129e3ac416a8ee6929f021c02e81e1182a09c446ec7910c9f211c3ce42d580fe002411b8b25037606cc168851d0c2610e404382ad0e261b1c35f81a109f624ec7078c070b7a17ec2fc82011c32385c63382d50672461a16ac713127a06cc03180e505aa33d4221835f01c5147604381b30e161c4c893873900c63af47718f210342078421f8ead01ca03bc0758e63233a3a02168c0870e161c4c8938739055a08dc144828b0c9e1a4c16782d10a3a3af47718f210342017460a843f2311147611b87130872184c4a7851d00ba237449d451d846e10e4309894f010e1c4c77b808b0a3a1cdc3c98c151d6203e422184fb009e11ac67a80a90a4707441bc451d81161c4c3b1881f018a19940d0851d033a148c6fe8eaf19ea013c07c81d10151253e0438e831dce022c027805d01f202b460a841f08561e44788873506fe474a327c70b0e720ab411b864f0872184c32f881f0e6e1e4c4a78ee712a7017460a494f846e1c5c38989530d5e17e44a78a9b1c1d254e38989531c2e2a6e60a88dd89f63ac2327c28b0512021c3858713224e0ab47408ee31e42017460a804f087e1e443c987350e6e1dfc3b1881f0cbe09a4327470b889e440a327c08b0e26449c39c8ebd055a03e422180a9220605e4790843f034203140b180f102163b448ea8e90837706cc39c807f164a0ab411b80090e2e1c5436386bf0b8a2bbc0dd808b0e160a2432788dd0d5e03e48cd8a9b0c2609a478a8c89009e09740568e6308560fb47874a9ba43a48243898e0f0cbe207c39b8793182a3ac427c8ee28c9f0a240439209055a08dc389871119560b3c16882691a0a3904707864f01f2466c54d80c502be148c7608b09a1b60de254dc08b010e48243b087630e6a1cdc3f28793182a3b7c7718381080e013c90248dd8e2a1c4c8fc8e3c8e1706ec5778087001248240d9873900fe2c9415682370e163ac40f08c150f221cd43ce82710c26466c75e470b95de06ec043800924121afc36385c50366)))) (q (q (ReplayFast.packedGroup 6 0x45fc16e515da3120892895c227223e0b72419c84910661ad2890c6ad06054476076823b0556228a881c0df01ba1c44389843508723c5c79890f78b6e1a42878c059007e0fe403744278e26109a870c58904693c3e06f80dd00b21c4438986910b6e3bdc2c48ea31d560fcc8ef4ef781be037438887130b4e1a42451c0591dba1ffc3cb8223002200144514edd80b21d443bc91749d7f10fc4094ead98263b22748c29d1d1b1ab417f4e898ffe1e8a743c7130e2a3bb43f4c08f0fd1304e0f28c129847018c0da84b102a9307e3b483d30fbf1f343ef429581161c4c38a8295050530763b080c49833065c8d481ba9647023c5914c138e261c540478c128e7f1cfc0df418780b2039c04b806f0e6a1d620b9c2b906dd01e603e807902e606940c387b88d7319c436386bf23e10d2e8b68111032901e603e808d00f208dc35c86cb0e2a306460d8215069605ca60dc0311e5930660468715003a014c027817502ee06940ca4c13856a0a1a591c7130e2a2c8a3e5c8490f95224602c80ed033606fc0a2888f9a161e223d0c8210f4105ce447807d00f208dc35c86cb06f22f6c0d7832702e5223e03e81ad0d961afc3888715066a06bc161836e80fb01e403e8eb523ca223c7448079046e2f8203ec88f1d1201e411b889100c2011c07e807c912301e411b8e5300b2304c1b8835f226a468c757823f049603b47588ec303c60cbc11a8e99037616ac2d38eb91d8a10f4388871314f222445278893237e3acc15880c50ebe1d8c42288390f0a1dd40e2814b0a8a145c24f85391d81304e03c82370e221c5415c836f01960c0c12586ad1d852ff607b829d05f52f1604580f7053a2f125c9d1351d692c8e0f582bd050d27864e58a31024a25da447c12313c201e411b86b90d7e1c4c591833b111e29dc38488051ca608fc1228eb11d6a0adc0f182350be616ac10d8eb9141e015c1f68eb696471c4c4e549e18d721b2c193473b8ffe1cea42ac0cb01ae47ba41fc6a50d191fae0d491350d721b2c5ed8f2d030e0c9c018801d233e08520b9c08d0e2a05dc0b98031003a044410a829d03291f26420883e8ecf1d9c06247b9a26a467a03cc71300f2265a3cdce9917b63a1a3b8c7f71002215203dc79b223a0b5a03cc77100f21ee403d8eb48f732c7438887170e261c5404681af1e5a0dbc0188379050e061c15289b08ee301e436586bf0e221c4c38a8b1d0f921dc40d681af06de0cd417482f5045e306c3448b1518251dc603c87c9163a1ae435f87130f720ba417a827f18363acc3b88255045e1c247618c130ba230723b8c7110e263ac4157894f0b121dc23dccb1d0d961afc38887150f711f2658e86cb0d7e1c443898715183e0ba43dcc36f0366093419a47718d122c5203cc0790e261c544f040798d961afc38887130e2a2c7403c81ad035e2e4a185c04306f22ff2132c6e70a361c9203cc28904fe3acc1328b1d06161f2442687b90e221c543b881b306de0cbc758805d23261e5c3ff87510fd601e41bb82591d5e394c0768b2300da0c2401e832280f30a2413f91dd1d66468c58e80431d6a0a2c739808b009e45e405680e3083e10cc22684511d7a01e475c4771963a1b2c35f87110e261c543b88b9386de0cd41178251049a457434480428ee31b2c35f8335045e0d84126915f00850d2e19381a5022205da185c34b069a0c2c18482650ee12ca645e83788ee31dc45948e530ff639cc14582591d691fee022873981e643ca0d6c1ad0e711dc602c80870e221c5458e8b2916460dbc06f8197036606dc0d48e991d823abc07681450ee21ddc42288210e921d94062843b086e1fec75e4b2380b20dc4591833f0f8a20843ca9193049a3ac2591c2891d6a0a2c73986b90d961c4c1bc88bd16452ca635c86cb0e262f6c591c32713952c7616382b900852c56326807e950306bc39c86cb0d7e1c4438987150592010c163836f18320cd245ec0f523a922ee21580ac8e6f1c4438982c7088e1a84346452184fe0b2436586c70d7e1c44389871500f6148403f8009055a2e4c5948b15163a2c8c45e88bb2382192c32a85c5224e2a0439b8b19179f06bc39c83348e6f057c2ca80ef01e21cda58cceb30c263af2540d1a30d721b2458d807d003a011c022804b1e5a126c0c98b190a1a2a025c9c2c90a42002403d8b929637032c07d91668a4301ec58d8521172708e4122884b1cad2c7e8708e52962f08e4773452184fe2c5c35f86cb0e220b1c38a8b1b066a1ce48ee8e4105920dbc1bc807b23461c4c5948b15163a22fc45d84470d221a3407185890d2603940e681d318462a0429f852102ba3b0258dc715058e1c4458b836f00f6468c197916505920de42db85a71dfe2c6c8ed844701f6038c00d90dc96372c7438a8b150e222ca416483790d7e1b242648b1b0a3e2c7c7468ec0963f057454081d109fa2c7a58bc2c700f60b2435f87110e261b2406f81b3036e06a4348837922c616dc2d384c9162e2e4c5e78b29163a147c58d4c89821a05325e7c24706e63b5258bc71117aa2c5c5e78bcd0a3e091c797407b99120b2402182c723461b2c35f87110e261c5419a81b306de0de474884510d22169413080fb009201ea748c4470d8e1afc38887130d221a342fc85c09d17111c0714e4185520aac76c4e3d88a614fa644c2c900860b1c388871317fa3066117868904a2) (q (ReplayFast.packedGroup 6 0x3bc8b18b2321ee3bd478a82a908763c925e4c15b00b21c44389871519360b1c1b7832f06e23b9c11f84470d1a1a4434986a50b122f247834c9b82b6016438887130e2a13ec163836f065e0dc42238b530e6e1a3434891271e461a4c35285891dc6090c7828bc981de0aac8954b53888e1b1c35f87110e260b1c39b8691065e1702133c1e1047e099a409c45f01c51e0638a808f0e260b041438035089a1072139c7630e6a01c20adc7110e26037406f81af02b603bc07382731d6a39cc8cd883f233909ce0d482728eff1c44389868d21ee1a94780430ba3363a0a139c15b01ce03bc07691b516461c4c7658ec91cea466c76882731dae184c77b84fb1a7a01ac1268b9c84e7056c07680df01ba1c4438991670d19056e8da81af01be0374389815b04e63ae489390f7233909ce0d481b704e606bc8da8b2323ba065c02c91750efe06cc03f82b11d3a2d4c185816510261e02185d1b516461dfc8ba807f05623b24185817919391dfe8ba91b50616056c5e48273035e2c8c8ee819700b21c4c0628761108e1dfc3f281b300fe326c0b28013021a3a8c74e91271ce1326e0d791b5164647740cb8059018a1d8442387e504e60c2c3898ca11d26449c64d8013021a39c68c28ea699371c4c7499127061632840d791b5164647740cb8059018a1d8c41c87750ec2211c3f2827319363a6c7689185028e127c7504c9b8e26449c0bc81af236a2c8c8ee819700b203143b188390eea1d8442387e504e60c2c0be8e71237e127c750918519353a8606f80d706f60f7a749c17902b60c2c766817d178a39f2650c179236a2c8c7648c9d82fa2f1473c47698ed20312139c1a9036e09ca3bbc7e108723bf2139c15b061606bc8da8b2323ba065c02c8777179206cc8ba807f056203143b188390eea09cc16dd1771d5109ce13991b51646056c3bb81af036645d403f82b106162f248ee81970e2613ec16d91271da2465475342db82b606bc8da8b2323ba065c76691951d4509ce0d791b516464774185815b1792065c02c877722ea01fc15880c50ec2211c3ce871302f2057416d82731e2d0b6e0bc830b02b61c4c27d82db224e3b440be8c9b978a3a0216dc4fb01be3b3478a817d05b52f2606f80dd0e26459475f8f1722063c62139ced3224e05ec0be8f211d263a0c3098bc9051209ca3bbc7e109f63be20adc1af236a2c8c8ee819700b245d48bf815b1d8a3acc8e082b10189056e0d4815b0e261c543bb8c9b0e2232848ba83c706161b1c35f807f0ca2192c64c8c9d0d5a16ea3bbc1b7036645fc8ba81af236a2c8c8ee819700b201fc75080c505621ddc0868e9c82b7056c0d9917f22ea06bc8da8b2323ba065c02c8eef1d5603140db83c70d7e1c4438986c90992473c03f4eab83660c2c0d791b5164647740cb80df019601643af8761108a211c3a487850efe0594001810d1d360704037854507e611ac3568eaa9ddf06cc8bf9175035e46d459191dd032e01640b08ea1018a06dc3bbd1b51646065c06f80d100b21c4c03f82b11d3a3be425284fb237e3bd43bb841d10420dec1c487db079a0fb47774ea1836e1d8c41c8775032e01648bb81b322fe46d406f80dd01ae03443898ea909f63a9c20e90e107123a820adc15d02b606a40db917500fe06cc1e391b516461afc38887130d9213248e391cf85623a7477c84a51bb6195c6f051c783660c2c8da817922fe06bc59191dd032e0164062876310721dd48e3817d1ce246fc2528bc51d0539c65e28e70a38f065c02c8ef7239e3a6a8e0d17f22ea46d40d780df01ba035c0688713233a107487083891d6d46fe02c8146a33b46d459181af163301e458c8ec4a30b184c20550e18ec620e43ec875f108a1d241bd803500b200fc1f68071079e08dc870517fa2ea10f403f51758616037c06e91658e221c4c41f4ef7836e06a4769430ba36a06bc0cb80df01ba0164388871306163ad40d981b700123a7c78386911dee43dc08685891e123c041f9843b094a051c88983d2a1ef1c4438990f69e4b09241f98c1f80b24842185cf25236a037c06e87110e261a442db85891dee0c2c0d78b2323ba065c02c81b703523b2476a8ecd1da60aa40d983f308763a6c06284a5183d3c9600491b49e33449c79048bb894a0532185c30b236a037c389871101ba1a340044813821a471a185d1b5061600222cad21d1e3610d4792430b861606bc8da8b2323ba065c06f80dd00b21c4438986911dee16dc2ca828910260aa414581b71e5e45fc74188bb23361d24790884522063c363af80c49177032c068805900ea43c403683f31e1a00e445d8e7c902746d41858b23102516568da830b16461654409c1b71df1165638b91b516461484152919b06161a4c15481b7236a037c06e87110e261a442db8ef7035e2c8c8ee819700b245fc78b8f21086a1652185c1b9236a2c8c0d780df01ba1c4438b8713061610fc21b843b22ea204c3f086911dee16dc78a8f192336435c16d8191054a3c340be828b07f22a4a185d1b506160022787d16501890c2e36491b501be037438887130d2216dc35f8513036613240dc8ef722fe2c8c18583791e1e0aa474e8ef1094a0dcc5a64f0f835e46d459191dd032e0164062875f0ec6211441c87490fb247b4787517f80d2476a8bdd1dd1d6607848ae51758e2610dc21d91f6a2cf03bc3528ecaa2cb) (ReplayFast.packedGroup 6 0x3a1a3f2c599106620423b0c3c71df23bd474e8381181a12943bd87df0799195e38887131c3e385c3288e108cab3bf403f459581c203543898715050e0a0c0ef82892355099e04d815b0e221c4c16487e500ca0adc13384330b2a1dfc03f810501c6251c32a893c8b2b10cc15b83c71d0620fc2ca42678fca32943f282b716460194164809b02ae056c38887130e2a099c89a836f06e20cbc32b877f00fe1d840828e8301c6022c49e81910c2622ac768817d1d011d860ad8ec91d3a041408680e31122022c0be8e788caf021402c86570ec20ac4062876310721dd42218e7a8ec3111c2218f1a8caf110c77842678fca2c8c04d815b078e0cbc751883f00fe1d8432b8aad04cd3a8e3f2832f1646026c223807f0ec2195c22282668caf0f1c35f86c90a26132432b47618fca056c15b832f1646026c04280591d3a3a0c1588ea7018a328454887608caf02143888713021a12946ed8de10cae0532652d135194939ee8bb8ea2911f223c0e24ca187024612133c2671df12e5e70d8dfd0a36376a3f2c15b0d961afc19a87e516832d0415c807f1d7e10e474185950e163c823f2c2b902b6468c04d87130fca2e5c0828e83107e038c771807f011e24f43098ed8972f1f9415c815b0e22468c35f86cb066a44d404d86c7194201fc73d8199172e150c25e81051d9a17140718597127139ee04d87e519423b5c03f4ca18e2a0ae40ad871106de1c4c3468ca105ea08fc46447e5a26a1f942228b968fcb111c03f80850fca3ab42218ede9957016473d47e5888e01fc15c815b19563a0c77183810fca0ac46098ed89957111c655807e9daf0214756c059056603143af8763108a20e43a487931cf708fc0368005044539de89a8059047e464c75647e5a26a3b1c15c815b088e01fc06780d52346026c0428059018a46c43b0817d108e39dc3f28295230a3b62655c08500b20acc2cb823f05a92e5e0d081991da52d4e1579192968310cc41f4419820a1062548c8470fc9106604782b501c50586048841882b30164062875f108a1d24038800522b9026e0ad81610136039407680ef01ce2a4476b82b901161114657409b82c2056c388871501360564161836f1dfe0de20acc09b02b632ac0ab8715226a041477b808b10d206440ae885a8137026c0b0871102b62d045a990db02b2191c0218edf1e0208ec5cb837913092d4e04d81610e22056c655854302ae1b2c35f9135057204148d1833501c612f40458ecd1cfa06440be885a96830584655807f107e2c2603f8711058e056c38a8b0906dd20fe3888713057620fa0acc70b22c5026e655815901362d0400447d9818a1d7c3b1884510721d243ec806f000e0f325a0c3c702c21c440ad853f0a861afc364854916a6131a04dc159078e32ac0b0808500b21b1c35f87110e2a39ec03f85c5087a026c77e87d910721d8c062819902be2a4402190db1d8e165c11d8b409cf70f1c3888cab0d8e1afc38982c70d1a1a4435085c082b30f1c0b0815b19562ab40ac4ca582ae0cbc0dd4aad8e2214fc2a186bf0d92152419784c682b30f1c6558161010a056c02c8b1700fe10f4788809b0fb220e43b180c50332056489a8ed106170ae47414159878e32ac58b807f087a02140ad8f1100b2058404d87d910721d8c062815902be06643ea88450eaa055c38887130e2a10046528eef012600ec04c8403155a436c0c8409b887a0f1c388815b0a86127c29f805906160dec1c08f17013639ec1e94f178e263c56048841c9e230a9c15882b31db2023c0828cafa346038a185c43d0e22056c2a1849f0a7e01641e683d507e2165c1854ca78d261c443898715195e19346534cab888a0582653c7151956329a77ec2ad05663b6a77bc065056e038a76bc71121b639d2652c3c70d8e1afc38887130e2a2c5c2e290db1da23b5c763861319492a463888a909ddf1c4486d8ec9052a39d258bc6c70d7e1c443898b169dcb0adc7414ecb858a43da73dc3f10a923c7258bc2bb0d1a1a4435185c08617152477242db85821eda0b0c6c70d7e1c4c38a816109ee3cc473d91271e2e3bbc18582670332057c76991351e0e00240218b171dce17142cb8b4084cf3cc4158843d010a0164062876310721dd41338ee7065e0b6a133c2b1087a021402c81e104ce165c765915c8617039c1854eef89ee3aac77c4ecb84763c1a652c59719490a5615a829484cf021402c91351da606641334eab8e261c548c84ea18c92358a741c0910e263a0a5e4c44117913a0e2208105193b327420e4c9b8e26192c3268cab02ba2c1a137c0ed01de326c7684161810a056c02c871302c213dc73d8091224e11343c0841d1e2e3be41c48f11007e0fb48cd8e8301ce3a4c15382bb058a3c1c773828b03c208ec13780710e6a1e7a749c091089a1c4c20e80290e22204e409868c9cf713dc27c8f209ce708ec16e911f232539c607780e71cf509ce13980c497931c4c5e44ca1a346451264dd1351e092f26048841d0052204e3898091102610623dbc7130e2a1fa20b0c15f02ba05845e48c9b058e3aa4042815b0e221c4c38a836f06e222447699163226a2c8c7838ef901de09141548edd23da1ffc21987b70d1a1a4c16e4c9b858e111c0ad87110e261a3464d80910832107422f8c9d8052038a64dc4470e221c4c34885890d1a1a8435284fb1792057c0428f051e46))) (q (ReplayFast.packedGroup 6 0x12e02590d88377174c89b417780924362062c7650189056e082844301c5051608291a48137329c6564079808a43d2034c7110e2a056c034807905860dbc1b8832f0136051489a81bb02ee112c32a4145813601e40ad8686813701e40ad87110e2a0b0c1b7809b028a0de41338a810fd5099e03c81450012056c04d808d058601948d487150e220dbc1bc81cd01c6114c19780691d3e068c7834145813601e40ad87110e2a0b0c197836f06e22c8c89a865504de05dc229807e813701e4388832f00d247840dd40799192099c048814500d202d405f809b02b61c4438987151d623ad403c8eb3057e0dbc1438371006a165420e4079828a026c75a8eb104761c4c1339127080201e436386bf061601fc02185c50a522d143298b20861701a405a80bf02b61c443898715058e11341b7868d06e21a4c3f042679192099a137c069013601e449d8613153505de38a808d02b605dc08391a902f206b4034826f1122068c769426f9d3606747544267828a01a405a80bf0136056c02c87110e261c547588eb50476099c047827f057e0a1c144836f03be46f2133c09b00d202d405f815b0e221c4c38a87771d660b1c1b78371128e1f820a2c0690136056c36586bf226a051419a81ad1d5e0674760870b0f5e114c58b406982b601a4137826706161a1e3c780088617056c034826f1dca099a137c15b155a0c2c3eb4267919201a40a28713224e026c02c86c70d7e3ac475c8eb504760aac343807f0086171421e859722f623343ab414582b60c2a034c09b00f2056c38887150f262c8c161836f06e20cbc034826f155a02348d481770fae05e40839135052a1d84309807e80d31e4c0ad87110e2a0b0c197836f164601a40a2808d2352099c0048379039a1472133c715028a02340ad8177020e46a40bc871106de0dc489a876105620a5403f414581361ddc75982a9052a3ad2034c79302b61c4438a82c306de019402c8aef011a46a40bb810710260de40e680e3086601a406280870112099a034c0590ebe1d8c42288390e921dd40a2832f01360164034879b1d3e478c8db48138e2a02340ad8177020e46a40bc871105860cbc1b783711646019402c91350caa1d840678433010e46c406288131d352bbe3c9832f1646026c75e877723ba3a6414a8eb523da10cc21a8ecb1d711e4e36586bf0f262f3c556c0ef01da026c5c98eae8f271b2c35f8793179e026c75882ab055e3ad46098eb28f271e4c464c1ad22c51e4e3c9809b1d6a3af475888c9086e10e45848ec0919308ec04d8ebd0112016406287570ec646e475947938136056c02c86cb0d7e0cd40d68ebd1d6202243c98b4101891e4e3af8763108a20e43a487931955204e02c91c88f1f01943888713089a0b1440946878e26449c04d815b00b21c4422687811e2e00cc1c4916d1d6e3ad475c8eb11d6600fc1f680ef047601c43a488450f1e30542c4858f0d0e1a84761483f8a96131a3ebc15b01da03bc8fd8e708f5f304c3bb46558e2a19523bbc09b16311d8674e88911d91195604691a902ee009408880e301ee04040ca44279e261d2214ac447107d099e04d815b0e261c5475e8ef5240605da04dc15b0e26026c13380e501de0a54738808b233609bc28e807f00863aac7768613084e2e7228ec2c7088e32ba14ac26701ce03b405c80b5016e039404d808502b6016415c913506163b4473a808b052a468c0718ec90886111c766807f19421f9c41c87750f2639dc763832f22ee3a6a213c06b1a790b6e2cb8e0e84db46b43eb42678136099c32a80c305b601fc00480430ec210f428e8eab0eee08ec13642db8caa10cc133809b02b601a438887130e2a191c163836f0d221a341b8869305b61cdc749842700ca08bc1bc810321b6038c3d791db1191109e0618b090f5e1f842138ee68fc3016473947af9e0a10dc78342db858e191c0ad82db1d263bd421b8b091df11dfe0bc81d48ec3470c785465584ce026c3bf876100fe002402186550f5e0914136c05900d21b1c35f87110e261c5459e8ba3173a194413486130c962e6c13691270b891ebe133876100121954021807f0efe026c042815700b21b1c35f87110e263aac76c823b17462e743288b9b0b8a0f1c3f08b9123ae0b522cac059047616523b0c77f04ce026c0ad80690e221c4c38a82c706de111c39b86910ec20194117837923b623248e647618e261c44163826702b61c543bf876105521ebc223868d0d261cdc1b783710c8e021402c8b091dd23b9c12481a11e1d22ee086819f11751ebe3bf87610552056c3888715058e0dbc1b880590e2608ec8c9878f108a1ebc16e89478d261f56223868c8ec3056c1638059088e1cdc7498eab1df61f5487b832f155a3bc41f987608fab1dfc0ad8267058e111c75587371df6092438887130d2216247498ef50c8e02140ab80590d8e1afc76c8b090b82390416a8b9121cd1dfe133809b0e261dfc785800900863b6c3ea8c0d1d563bb4309823f17391f560048edb1e161b1c35f87170e261c541e385970b8a383c64c894704c6184c1348f05180a466c152477f84ce021402c87110e26191c2238737058e3c243db86911dda16243ea877f1db62c2412182af15de3c1a3eac15b058e3a4c78284470e221c4c34885890e6e3c2402c83f307020f3c3ea884504961d2403a4c0d8e2645224a3ceed057e) (q (ReplayFast.packedGroup 6 0x3b4438d4e519092402a726c77700f239341448e4f809e03d40568e6111221d8a726c1e105523906138879f0e8e088a685c03102320c9c10e4c059d4e3a943b14849962e2a5c58847f7858e038a3bbc7771092301235ac7f70d69304e8e88b109093091c402906a8f2f04340cc87591a1646823bbc797208203c46098f5b109203c40cc8373009e32bc1448e4d007e418c720837300b203c41549199037e10cc3c691eb05ba1a4c3bb4e4d8e7e39060bc8d1381f202a2657c2a9010e0b5c03d87b3000a3032656c19902f600f439f4cab81f2329e21580ac99430e1c1e0477781f21dda609c797208203c43fd88499f8205f41b9828b0552021c424800500f52f7e0c78bde8f2f1e5c6098c05046e326e07d808098273f04075828b18263fdc0c08041012e1d6439a875700da3d6a609cfc1176e3d6c01d80eb051606a47718ee118260dc465080c701923294807810f02aa0ccc64d810f00a62bbc0ec81dd08ea138488486d3092a0e3401b4ca580762e6a650c03b03aa326e0bc8c15812e30343ac4c13807603ac14582a905ae1ecc606c73500d91e5e3cb8237048a03cc7ad4c05848a3d6a5e7d063085f10bc38d4b91871a0e2c369442f809e0a8c21780ac8f2f2f3c7fb804f01ea3b8c770876102f201e47ad805901de00f45c8806d201e1d243a8832b23d60c9c3cb871b1363013c1518c05015a18d44d882cf13f11e5e19980631dc206a477180f501160aa4043835f0f2e038c0189109086605543f184b9034241a2602c04f054602b431d863514e92f3e7718ee10f352e6e03687b516212e4e151871a8f2f013c07a808b03523b8c770837105ba0b5c38d8797051241ac2c0821c972300f4077806d0e9602f408581290e9219540cf84ff02c92d4e37a85310e5d2d160818464968301248794b3d8e8e2c5a3c7c78f02c92c863b184668f3701343cd4b1f81de08ec779859100da3fec01c879a8e770c7c39d4b198f861e224a7c7010685213607891b280f70aa403d4849810647d2423c05d22b90b5602e82d4908b019c8874841808e43ca39ec05f0e7920e60418d128a3b06a428e474d80be1d3241bc43722e1061e0418186906b019c8b4483180a6448a0adc06702b520be0cd91be904b066c88e4823855e253a410c069163d201e066917880e30164038406d80b201b2039c05900e501be02c806e80eb016403a4163810a058a111c05d044509c6043827082cb02140b24167810a059a1e8c05f07a10f3e02f83ce812f020c04b44078112101a1e6c05f07990f5602f83d487a7017c1e9422980ba08a2112c05d0449089e02e8226828f016c0a3414980b605220a5c05b0295101604484048813022420440998106026213ac08704e9102e044840a8feb21043fa48019082201a3d3c8490f4d1f0e41c87c28edf20e43b747e3908a3c323e8c8450fc51eb63e887ac8fef20043fb47f190021fc240ec82f103920564178814901320bc4044733909a1cca40bc84d102d203e426880e8f9b1f3441247ff8ffe208a3e3c7ff0f8d1ff641087fc8f8b20843e2478b90421e2a00bc847002d1ad641b86b48ff320d435a473390621ad2288c7f90a21005e39980168e7f03b402c873e962f01745a94b11821a016c77540f381e6011474241ef8dde07ba586c08f22712c26047913a95df014c8944aad80ce435254dc10321d9105604884148163022c05840ad811602b220bc091082d106e048841a8c531c4c314423580ca08d2143c08f050d09f6047827c8503023c1404283811e0a0a540c08f219d0a1604782848e5f1c4439744978db2125a316c7130c590f8603383e08103018404040ab811602aa054c08b015102be04580ae82ab018c0aa45878dae161a24ec6d90939126636c8498892b1b6424a449b8db2126a315c7130c5518be389862e8c4f1c4c31343278db60c9a384c6d50e111c3636a870c82e302340b8416f811a05ba0bac08d02e90f8e03383e287cb019c1f243df80ce0f7a04dc4010135251e1c79106927701a473548cd80d2399a464c0691cc922460348e62902701a472f47ed80d239723f5c0691cb51f860348e588faf01a472b47b180d239523d7c0691ca11eae0348e4e8f4701a472647a180d2394a3cec0691cd11e6e0c587608f2f1a548368793858e3a2a03dc07b04e11e3e27f81288f0718fc38d473f8e7e01b23bfcf4303023cf23bec569006d1dde21584668eeb18d438d4765905e1eaa2c8c0ef0b211d8e216871a8ec303d404580ab219202a23afc75f02fa05ec7cf475f9f7606047f9475d84e21e743d188470ffe1ec43ae82d7012e0dc43bf4757809243d239dc2d705ba0a242e8908904ba0852385c54d21f50f9e03383e68caf08ec32b46878f421e0a32bc0ef11450a5611c82948ca7067c4514295847e3daa04dc6cb0d7e2f3c14a407d80fa1c44389865301361c44389815d1622326c586409b8e261c5404d46539c36195c3268e0e85b71f343f64295883a304c15c86bf0d960cd40d991a30ca61a1c0458295028a01fc0348e5705721b1c35f8713163e056c72f85c505b51a1e89a80691caa394c15c871303223934343817d163e22cc0a2468780d2395403e8713032239340be8af08cab21143be465380d2396430982951cd5165600b873b0f2d14a604681b10289107602490e88617069c071426f83c60862133c08f21a1) (ReplayFast.packedGroup 6 0x2c448074e5f80c606cc071843324260ac439d906c981b01e47718ee107070ddc15c80f7009e0a741c149b186ee06a40ea484d85421c6a3fcc36f0f270c541aa435b86b6038a3b7c2b9036e05123b1c29d05fe0d24056475d836e1dba38fc5630c59199620e80788cab19ac0714385893e05521c1c0ad06020d2631d871a852b1f343cc407980f240ac83a905f055e05dc7b58295109240541a4904501da0e0c7e4803b1cbd0e0e07c808b01da06640d98063010a0abc02e8383212619543f187491d0201b21c1c08b01da066404282af00ba3a0439d806d21361d243ae87e2869341d4424901503c20214157805d0ec6039405c80e71f92022c39d909b0f26424c2cb882312a60a243c88799232e22f432787cd0ea23ffc13a865f0cca042c01e83490d26005c0398a9b070a0e0c73d90990d3a1c7c38387f88f27022c39d909b20ea0abc7818f0508861e4c2c489530f321f3432f869316411e4e2218f031e0a0f841f28393072213044d847638ec63f243c6c03b1ce91dde02b83bc8ec706cc03181e1055e017404580f50eee16243c690990ede1d8c84d859721251e3607a808b010a06843c68433087e39923c6cc1d0fc6193c3a4827100da0a2401e88bd1ffd1dde157882312a60a248cb88bd0ea23ffc01e806c8ebb0abc060843f1d02426403687630e9216248c689528e7706cc03187928e1716241f04655886610f473241df82aa00cc1ef41278e621e1a03dcb91078101e63bb8079047240a403d904303320dcc0938f6303be3f142c8c03b02fa1cfa0efc2ab047206641b9804f01e203e40ef8179037e1cfc3c6803f23d641dc16b842b0eb9077e07c80a901560a2421582d720ee1ecc01f8c0c824f410c1b99029033203c411c82ab024e01240be81bf0f121e343a387c323d621341138343067e077c39d41278ff63f1203dc77700f208e481482ab0352049c07280eb01de3f147b1808b008a01ec0308591100a42242c6858f2116394c83e412783521ddc03c90290eae19547e2870b0182068409390869cc7114c7314b1f870e0f7a093c2391ec600ec0368749231a3c4c15586532022049c00e81551846127c25e908520fa088c1f880150799049e11c8f63007601b43a580bd0e621d248c68f130556194c808822303be005400881271ff6043c0aa8c23093e12f4842907d07e20f32093cf63007606040938097063e0a2410a821d04c217fc54d470b80ba0aac04282391ec600ec03687490fc610cc8c68653202206a41138589163e055401983e720fa10ec3859086963f162421980631ec606a458f9087087e10ec845907d21be0b1c2599077210a0fdc43891cc963f162421984bd20fa10f42c7908b21121a84731465580f21ddc81487570ca926c619586d28f1f0aac2c686950cbd19560d482ab04723d8c329901100c6022c07a804f0caa0684843876f21163bd458f8749231a089c2c485970ec641f23b7c2c722011d8e22789b08ec3157431646559dea3bcc58f879b0ec21d243a58ffb02f2195405e810b007a1e3a3acc097024e1dbc3ac459196222a5c11342a38c6218b203dd1fd202101e63bb81e1055601e414582710f3e1d1c11c8b1680f31ddc15182391f620784043807901e20dcc03d8289009e03e475d8ebd0ec501e61518fb11d763af4811879b05463ec48118777047201e47a885911fd13a1e8c68b16936312f41f242a38eee0a8c0cc817f047203c41b982ab136206fa741c44f07bd395e72b8b169cc71cb47314777a04e1ddc82d4e8181f20abc0f0805d007200fc848842b015a0a2413888230f3e193c2c48735183a437c03a83c9212539ee07a83f907f60fcc8489097212610ac2a78e7988861192590c0f5164139de353871a9ceb0abc72fce5f00d939ce1c383bc9ce300d41df4e6ba2120862734c6d50e35399e25281469ccb038c163909a9cc70b1c34749b19cba1e12151c77704720a8a3aec28901590a8e3bb81e105520a8c07789b10eba3eec145803b04e230343cf475d82061d7272fc7491cbb078472e475d93620a8c3bb8e5f03c206a43ae8e7f01de01a40298e55021e0ccc1958155162e465c3a8806d00ea00fc7e58b911cc63f6425684930da615fc1e04e639cfe01a41fd83f11fba3f4422184bb1089397e0d489b105461ddc0f0875d1f3e164658b91970ea216423aec0ef0552021c145803b0eb926c64d882a30eee03e407782a9009e078458b8791232e193c3a8827100da0a2401f80ad0856411a343c72d0a85058e0b1868704e926c615189b10eed32be884821c8edb1db458b49b181ea06a403489b1051222f472f91970ea216446578e8f085d397e0f082a9044532be077859100da00fc80149b181de07841548caf04e20dc43cf8735136139768c68222936303d44d881d5031601a42c88e8f0e35393e163872e8e730b1c071843308a61d9c0d08f8285471ddc39c80e501d60a8c79e804923fa3952151c73901ca0a8c8ff8f528ec71d8c05642a3a4020a8a330c6611f0d0a8e73088910e360a8c727442d885a02b272dc0ab1092301272cc0e521e51ce63bb81e105521ce472d8e591f75396e0f082a90eae3cf472cc28b1c81395e3ca87c5067d39564248fa89ca70b1c726c45101c51ce63bb8e4d009a394c39c8f529ca7078404381a901ea22f40c5828900f60dc40ea4e4d9c9a3d4c5ef82a31d9e))))) (q (q (q (ReplayFast.packedGroup 6 0xddc00b823704861db47ee40179f3e042c1bb82b9007a078402e8e5d0e921dac0398e55136205e40948b170f22193c00b8271073a0a247e582fb0ee6096c7ee416581320114076806901ca1d5403c81c1009a08fc0b28ecf02c50596026818b02ca396a0e0c099008a1d5403c823f0572022c07681e1016602dc072805d03823fcc085803d1ca206cc39d815b20a6412c2cb895310461e44144801706fa411c0288ca683830ae4045806901ca0ddc0d487f91d023a3c031873b0ede0ccc39740bd97220ef2023c44307c1011603c865d01321d5403c82b9008a07040238f3d01d23d4c1bb80bd008a07040238f3d01d23d4c0d483770572078458b87f90e8e1c741354047808e396214ac4750929070602281c11cc2224402680e502c7058c38d416583660ddc0c581d482c70a8421640458572078405a80b7008a10747a1877f1e7a042c07481631ea60d1c1bb81a906de1c741358747162e02f611b82410eda3e12022c2b9016a02dc072808b008a3d0c0858ea9017a0a544248f4b00c606cc39d876f02b63e1c7c18f7b0b2e254c3c891ad09ee059214ac23704823a447c2426b817202dc072879f103e09c414483010d261a94330404581ca01143ad80e5016e09ac0f0829517bd09ae3b18e8106ee06a415c87f900c2022c07181e104d6076c1998535162e1cbc3c886750c9e39ec180426ba26a3a3a0e0c0e5009a43ca05ecf4302f63d4a04cc75500f209ac7798ef5205214f411f80bd1ff61e1c1c18fc5007601b43a4874b0e9e4744398878b1622025c04c90110512194c82181990381194e08781b3057204041bb83011d5605540ed83330ca61fe4298842f8cea1cba1c1c0bd1ff608fc15c90291dea3bcc04580f70706062c821878d00da00fc21790768f1b0664042805d0e921cd48e88b112022194c219921305661cec8454787a05205e41c18fc502fa397c82143839dea3bcc07b804f109a02a205ec23f2052042c01e806d0e961cc405e878702520e0c7e2850b01310e0e814823f007a01b43a491d1162240440d987350572021477a8ef300ba022c07b829d0706194c8218433033232b4909837105660c043fc867521151e1e0bc8181178a3f1229ec26b00f210747b143c988a20f82135c75500f209ac1e4853d1f6208fc3c6476d820a448229ec23f01ee0f2475d80691d0e1d24036803f085e40ba1e4c23f0792066429e876d0f1a3eea3b6c53d0792068403482af020239743a4806d0076395473f8fdb00c63aac3b7453d8792067c0d08069011614f474780630ede3c7c1c1453d811606840cc8e99209e018c3b743c9847e14f408281e1055e0f24138828905721db4034806d00ea00fc01d8fcb1caa39fc3b98fdd04b60bfc354871a8ee70fcc1fd8fd11fb20e1c2598aac8a7b08fc3b6853c8ca7018c0d980e28a7b08fc036803901ee0ae414e80ad011614f41578653180914f603181b31d350f26157808700ba1e7c32787350e8e3074036807512a610cc01f803b079216247e5853d1fa11ce631a862c84d71d5403c826b0cbb10747a8429585123902135c10505720abc0f0808700ba10743b98f4b00c606cc1358f5303320a5411b82411f0a197479e817d0e7206fc1b891208e733a9c3c3465d81162ff45e280e306e205e48d74295883a09ac7a981990ee63d2c0d9806305720a5479e817d1d450a560cc8e9c84d71074730889105720ddc73a841d06ee0ae41358f8504b60bec181829f0d4618ac4cb426b883a09ac0d08f83055e0ae41bb87731e9606cc0f080631cc22244043805d052a1a4c180828904e2208c7448eab0b1a1ce47c34295855e1fe438e872d1f0e163432e829512a509ae15c841d0ee63d2c0d980631cc22244135843301c63aae1bb82b911261c6c14f863106013aa6730889107051dce15c82af03c22c4442482410ee608dc7c28ea78c9e09c41448e8c9d4b15742c34ea39d3606cc15c82af03c2224c58b87910f2a193c3c58271037e0a241b883010ff218c474fc6690c553a760458e9b81c610cc1354e998332067c8054e93803643ca135c2af03c2021c1354e8f9d4a0e0a740c37705720abc0f08849162208dc3b982fb0c9e39ee14482709ccb0aec17d479785761a8c17f4763846e03ca3adc2371d090c2e031830a8eab01e4813905b0cca3d6c3b18fc10572399473d90411d1e1d5408282b120da0664073803b1d021d2c3a787310f1602640e0c50703811d5603c810520b601e481386651eb61d8c7e08e6501ce39ec82081990076016404287550e921d2c3a787e30e621e2c21980990382107c2a284648eab3a3c0cc8e650572039c01d8059010a01b4740823720da0bec14480970eaa1d6c3f1878b087e10f40e0906920ca151488d8797201d3a3e0cc8e650572039c01d8059010a0dc439f81bf046e1e1c3c5824b0e6241ac04b809905123a3c06282b120da1a8c8c04e8f883e10cc08286ad08cd39ee03c86650ec63f041bb8101204e3d6c73282b901ce00ec7718ee11cf61d2c3988097051230341804e8180da08dc35283029cf73b8c770806d1ceb08dc5e74e6582f205f48208e5f820226c2606c6ab0e352f3e17d829f0e351d8e7718ee100f203dc5e782370572013c3b14bcf80f203dc04586651eb6409c771905b1dc2303482082b91cbe00fc5e74e5f81da066402c808500da1d2439a91d11cbe) (q (ReplayFast.packedGroup 6 0x198600a80050cc143863758708a1ab18e42c350d188e24552867cfe30435430e37890848a570df4295509b80ce018c23a84c6845308a454b8146a133220427e887ca12f1bc438450938032009c31f86430439424603380650cde170a845c88910de0f2c43c50878c7e395283ec36320f942160328063061a0cd283ec86510ba0cdc435507780ce019483ac55b0b811ad637486b522a9097e12f8080a0db188c31285baa0d30aac423473d8e7a0892832c2b30449418e24a813ea0c3442c1f0505f8b563c1282dc97b12ca0ce44b0505381be033c0ed504f8cf6158c2dd4fff819e0334396869082cf13ec0b34fbd88f637b61cb86d29aef0abc1144ae78db64322495c191032a04448b5492192562d4c37086dd125a248249fc44d0c3e0e5c20b492d8a622d4c38884e11f7a0cac23a86d90986125486f85ad0da52486163892d0a0213fc6b88923124237141b6868308ba038a496c2c71c2224fc6d5894106da1a0c28580e308ba3602495c6e31bba1b843718ded06d60db41b4904f0a6a24b449580e30a0235dc27f85031b3e2b9c04f91411ffe45aa827c92d12561b74397868301c6140422e8d76a0970ce462e504780c6055401580e2a08b019411a802d01c5410e41e90cb0ae1410638a871aa07319bc81bc6f30e5d40ce3708702a05f11d4815c6fd0da540a61d290278aae15c280ec3a30bc615c280ac7110e2601fc344c2c70d11404636f8702a01f06440c7804d01593a1e2c380571d0d402e37e84c2a007192c40dc557103618527ffc849025a06527fdc5571006205c30a4ff78c92156430a4ff38c86029c1524fed80a202c238fc091011e1c7a7f1c6410e353f7630487089fb720044154591833216427ecc6ed0e113f2643f851511053f0617f837889cb13947404fbd88ea14c437a84c49f77140c43f4fb5a1821c8a7c1c091011e0594045802f003618d47c14e9f8c623a7a7d4c62d0c5e18c43474f878c8e1c8a7c1c3c108613dbe287850312213dae40487bc9e43022c04782f11e413d46045808d1ea13d8e2708e589ebb155c2b94f5384d23c7e0478f1f1ea605f40c08fec9ea73c7c045808f1f2e05ec7da4f5183a206427a5c5e10ae53d0e323855704d2185a79ec85b10ce049443b4945916e140c4a24f31807601b2792c59d0da53c8631e82a49e3f022c047808d1f5640740c18fe28ea31d4419f4e9f8122023c74f4f1d8bca177446847518f8e1d4278dc41d06f13c66045808d03213c5e06a80c708d53c460c08fbc9e1f0af40f582349e1b040412681e3056e086417f8f0b8c721c6a5c1c2b703c6093411a4b5d97062dc41d18b5c83e307c40f986d29e0f1b4c0f983549e0b078c12882349e07152c2a04f0188720e042cb83d49dff06bc1a9816e9dfb1b943914ef982023bd60d480e29de711441f24ef18d5a110c2334eef856a0a4c776c1e504f93bae0198ecd217e04ea774cee91ede08fc8304ee9848e08e41228f5c9dcf178c2ee8d5a9dcb17442eb85cb1aa53b8e270875b88ea1d6a2bbc5570aed3b8676880e3011a0d5276fc6991db71c1c421406f80de0f3276cc62f0c6a105276bc4510e5d3b4e27d84049da3023c15f80e2821304240868f909d9f015c01b4ecd8aca3b2e37d86d29d93033c066872d0d193b1e05082a49d8310f42c583ce9d7712bc22783e49d2311247484eb786a62c22182c0f701590bf618280cd05f93ad686187249d5f029c0ca4ead8ede0de2755c5550ae5166e2cd8ea9901e200a753d0cb0ae5120e2aa84829d47179438147878de21e1a0a0c11102dd04f60a0801d02793a7632587229d371b342c34e998c621c6a748c38f07c13a3e24a86c32295206e2b883c59002206a1ddc3bb00420f12746c7a710513a2607c80ac9d0f0e241de4e818dde452a73fc30f06a939ee389871a9ceb0c3c1934e618766126a72fc6fd0991397617a86ae9cb71b342c3805707160ef272cc475092d395636d871a9ca315743134e418db61d52656c2f506f1329e15f836e983b1b5c3c14c05873615c25fec133093515862b0855f006d2f7e33b86750ec126c633b80e29093073c0e480e2903f0b1c345479f8e221dd23c6c2f106f11e1e2fe87088eff09e4314477d8dae1c6a3b9c1e505011dae3e4881a8ec711143b0c46101c51d6e09a84968eab18dc38d474b80ba1f749079197242600341124731811603d407146b7803a0852093d13f01c6022c0c84097837e049c04b466580a202aa330c3cf084e01c232ec1ab02064692329c05b094a20dc88981468b671b6c36b821a8a9b00fc077824907f201c229ec5630c4d14ae01f83ed079e01be213806e885b0aec3528391888e1a2a1c1c643086109ae12d8e8c83831b4c88480370abe08720b2c6330ec1058e17f80e108cd04a635b871a816715ac3be40998b5a16cc369407980a604fa034c56d0da5011637b872e807b0e4c1c886d2802f01e404c80e5002e19947b180e71f8a3bd477980b2802f026405b80e50eaa01e4022806901da039c00b8ebb20463ec401e8fe9009a058a01ec23f011600f415c81a902b63974819874900e60fcc1f683f1207240bc81b86ad0856153c23140b3809e058a00bc099008a039c07680b3017202d405b80e50eaa01e40b28fbb002e0ae41bb823f03523954087815503b6127c58b87f90a8a15343ca871d1fb61ff429540178572) (ReplayFast.packedGroup 6 0x2b6e36a8715062a1bc43694ad995b213f42818ada95b3368c2848ad8a573335c27e8cd8a56f140466552b58a0235ca959cdad09fa36e2958c50118894abe27f8e18a55b18ec73452ab8c7a41023bec6390ef92bae2868aeaa55313fc2858d7aa54f13f457852a589fe14146fe4aeb89fe1414575529188824a42951c4ff0a163612950c4ff13854a7e32886e50e414a7627f8e0aa537178c61c52998a0a13fc70052978a16360a6bcc4ff0a1614146bc529589fe1414701529389fe388259dc33d16754a4622d8160a49b0c54926528f8dde1b4a946c50b15a54a2e2659222a513146c390476b8ed61852943c5590ca24762942c50918a930de26f8c36a5071bec19a52818a0a2bfa93fc505154949f68a28378a4f71bc4935527985ee0b9407152778bc640a293ac6eb0e5d49ce30190e0a4e3143c6b6526f8a162ac26f6c3951bd949b62f8917ea4d7180c3844397806a00841cb4acb8ab2194430a4397872e0e242c385ff04292b16565926b158a141c56d526b8a12143c6b54acb8a1614142868acaa4d3013c055526795c2143c6b952659996143c55952639ed60c8a930c5cb20652d3e19d8b4e97530ce45d4525f81f202aa92ec571219a404292dc6e319dd49661cb856ca4af13cc8055255866e2dea5a4c33b1691334619c8cd09a67134426e8d32a4a71c5418a8ecca4a30e3c2248416a49f194477e4ba9866e2ea2926c355035e05c2925c7110dea1b4a924c44108d5491e37685c4a48b17bc2eb8bac8d6b0c2423986b4a48706f452b52418df2171291fc6d9223148f604890bf092a125c1c4812d006d48ee2ee85e3187d48e62208f14a3bb47746865237837a25da5fec3b517f948d60e8892aa46700cc010813e965b0cf45964b5986720cec5ac4e058ca23812918c021043548be19c89eca45b0ce467d522b867233ca914c5df1975489e19c89f8a44b11ec01b477d8e2a1df2911c6f90985488619c8cd6a43f1bcc2e2521d867233d2683c3391a0d486e36686c1098548662f48702a42f19342e88bd6a42b040c23552118bba1a62903c44d0d19481627e8c6aa4073ef478a520190521a5a8ffc6e50c9a1c827a5c5571e9547f62659150a3f7372c3268dc2a3f3192c3288d5aa3ef192c3288e26a3eb192c3288dc4a3e704944be51f1a1fe1b4a8f7c037063a479e23e86d29bc7147c6f151e5821e0cd28f1c47d02a2397a8f0c65117ad477e02b83c0a3bb0cdc19c8bb8a3b70cec4cb4dc98c9237228ecc3cb0b31269632585dd1349317e80887030dc6317a8c2d1851ac1475e1ef85c4a3ab132c8a551d38c962f5a8e7c81d10a61c8a8e6c5df205146e60f582bd050d452626c84db099a34d2890c4d9099a2812876c7c90e054296160868ca147136426d8c409a17043c685502587da40922cdc5c90b3540be37290a49e0708fc45146538346194a32bc2ab0cad3be607f88409de343b485141678342059a773c6d9205d3b162e58ee69d7b04147784eb985723be20d5c1ab1e0509ae082826a8a3b040c28e474d85621d3241bc05f106d061e01d81869d67015c8a441b1836244820d3c1a702a924b637a892c9d631724755480781ee201a3c0c0850e26022475e91271d72021c7598b231d621e0476286c70d7e46e28e4c715238f06bc8d34e518c66394288dc5a122352a0615e8a80a387015c1df51c1809e08728dfc3bf092946f62cb8660a373165c2e2888aa36f17cc38451b589ce452a8d9c6e30e0546c63738720a35f17ec7ec51ad8be643828d5c5cf1d551f66018801d043501be3ec8001001e01ba8d4c6cf0b813b6676c8628a33b03bc330502586fa00fc11f80730e923c4c8c683cf0186089a39ec6d1066902be07c80ae8cc3198439e4fb388a606dc396853e9aef07846bb4ac989fe2b224dbc339136d2b26286850b15913c467d98f112049466637486e30dce39128cac96b232713fc2858a1a92d728a4281896aa2e3177c8b84ea18bbe174c2f48e349abf46147508d5ea30b19343258d58a2ff1bec2ad85ba8bab17542e885eb16cd17565b685d51ab945ee2e88a0ca2f327a419c89baa2ef1bf425e8334a2eb45c46aa85eb16c945c62f685e9176145b61d483a516b5364e6c983a31ab145a62e485df0bba3572772cd551dca353a60ac03b1829459e2bc91659fb61a628aec89d17ae22628a4c25b0526160c89dc1e5043144e63698b912257159c01b49a58dbe269439051298b4a0f22586c1eb161930560738c14a24703b40364045808a0dba890c44b0a7d447631a85690822189a2cdc5551d5619342cd511b8d821aec36386cd04aa07b415b823484bf03f412f50658b2e4192887c1791dfd441e2a4853aa207066c078814c812f03a404b510188fe1b4a7d9c18302f63eca87dc1a31ccd43de2c386cd093543d627984f108ea126a76dcedb0d2d429632685989ee3193477e43f581de08ec15587e3029a1d24001806c87df0fbc1fa8f70a14743d485183fb214943d61fb83f9216143b61f683f307e242a2874c1e1108d254e15789529f033e041f48f76a12318f438d409b81362242810c6cd0d82131a2e1c5550ae116fe2e186c10b7d3d067a0902103023ee27a0c18302f63eba730c4751cc13cfe37990909913067c6444f3b9e763d0479a817d1e7d3cee8748f3b03023d32874c18302f63ce2873c63b0c62105a35ac5550d69))) (q (ReplayFast.packedGroup 6 0x4d4a9c4c4ff18114dc623d8ecca6a705b49594c578672315a98ec565006d4c2e2ee9303a71242ea970c66f207248a63b786aea2cb14dc3974fb58e0637e68668f5c9b7705b494c4d0189fe27c2667c4ff1bf1209e7da882682db05b491492f514ad05b69148a5b02da48a40f78c0f949213fc5154c0189c61c325fdc5e105a645947ae416d86ae05b23e7d2951b7505b691487cf26061f3c914836902da4b846c28ccf17f637fc93d935297f748a4325930a8f9f48a41b48715255a30043e78a611a022fec60786e70a3e1c9442790cb1eba177c5ee4d0194ba0b3c32593070e4e33f628f8a3a99cf00c498e4c019a0233c46738cfd0dce147c3258721109e432c7ae85df19791f3e6008dff1c061f3c167864b260d1f3e6eb8dff0f9e380a0b6c30f266205b25f5cc0109fe2faa0b6c30f0daa4bd4378836726e20c9c0b6805302aa0cd4137825126ab13ac3864c9d812232728fbd1f726aa38ba914c35724514e762828dcea733138c72c53958e421d047ae530184a21c22971c05304dd48a627e92e327321c54956922909fa2942914c4fd13564e549148505149e1bbc51484e326020e6c38685c7273e42f29cdc4fd0a0a28a29cad395245213f467a864b27364c0465d839b0bbe4e749cfcfdb204d4e762ef8696a737141466b5229a4524e6697a939789fa292a8b3c5df22cd48a6914938f89fa26aa914d3950e2a4ab491484fd14a213f451c9391059e13f43738a4f0c964c3698387209bbb145c28d8ddca4531c54956930d271e13f467a9397109e432c9148f5ca72f339467a86e70c961c829cac36927194e4e27e850517d14e4628b851b14714e3e27e8cf6a61b145c986538d89fa29528e7d1cf2717155c30b428f851e4e269c28f5c9e0f1c547838c6ea70f3a240c853858f5a20329a0c50526814dfe282937ea707141427e8d22a7033f6c34e537b8a0a4dea9bfc4fd1b494df627e8da6a6f713f46294c079c0e301c70b857910020dd2726c0671c994de601a847ea6ef1734755537597220efa9b8c71518de0d540189370a6e700f41f35371806a11fc0f8536f898a131c227853ea6db063c0c8804d027d4dae2c38057042931866308a02899f133c504536981be11929b3c47b21a5492e23d924aa6cb112c0b05363859a1a629b0c47b0da54d7e2208160899f133c51d4c6189a6289a62acc5509fe31829aecdab059e2fa29adc05103254d6627e85051b5d4d5e16786989b1f36ec2858d8e9b17142c6c553558c9238a29a9c33717314d4641390c10e4d185641488271032430430a4c458a0a141c622534f98aa142c6254d798896105a6b4cd791ad1368e0c7819301ea02b26b5ccbb074233326b4cd6b0a0e13f46b44d6b9ad614046d14ecb8dae156c7654d259a2e141c692534d89b6137450450a3a24e130a620d34d19b130de61b8c4118ea136462c4c37a69e428c61b534f9876137462a534d89be32da9a5d17914254d2628284ff19e14d1e19c833b13094d1652f8a1309b228d29a1c33713352d2e19c833b16954d0627e8daaa29317a44cc4d4b9a9645249908a349a974d0499e8d4aa68336646dc933f89ae349299ec4d109ba34c299dc3df0b7d379e046802d18dd352e6a584cf1bcd4ce6030806504c14cde26f89ba98d731ac26a8c5aa66b15643248616a6670c3c998c135064d4cbe28d851718b54cb627e8c38a65710342355329938a13544e0532781ee0bfa59bcb370bd217ac5954b37966e17bc61f4c3d8bd230f2619cc3b0bd231ca59dcb3b18654c962788494a647141c27e8c48a643135426f8a049e33031c06881db1e314c7e18d8037263b05b4637431d9412135c51d431b86360c7401b531b811a022c0c9531999f214046695317831e064c07a81daa47348e42185315873200da982d30314913c2e36b8f0aa5eb4c1497a92e4a6270b3c67253118dbe19342e89136a61f1bec117855b0bea16f2986c51b19c94c169828a48a61730041678dd70dce4c26391930790a61c1c34d5305a5ea4c0a8d8c51f23614c0e2808a1ca60311d42718494a5ff17042de845107bd1f3e32586e70e45185632586150d621c8a1bac2cf0f521f3c1488093032a06e41ba52fba5fa4bea97ac6d725e94bf628284fd1b514bee9528db4a2731c5401b831b22714bc61e5902e9b134bc46c48dfca5f30e2420d4d898a02362297bca5b09fa293a97ac63f20814bce02680a8a5e3141c27e8d7ea54f142495352d18e2a4b426c6d2f10a0213f46c652f19c02141c6c146b38d660c8a977c6fb25db159c3694e239c1613f471152eb8a3e145c6f34affa5d238042818afea5d313f42848af4a5cf4b84972c4fd25c7141c50d52e19896140463052cf8d9a1b0c96752df862a4936926811106a94b762f1917898df0d5415f828098c7318c27e8c6e954b4b74552850318c14b7627e85091545361696e84fd0a0e361296ecd8f0a02380a667d2dd199e140467852dd89fa141c66652db99764b662f184df25af15cc96ad0cd0e054b4e55a84fd156d4b4618a8ee6a59f08c42e252cd8c764102965c39b09354b2631c855b0be2161a963c6f90da54b161cd812309354b0e9618ad30a0e2bfa961c50f0a123632960d2c1199e143c55b52c18a0e14245584a9f953e312c2878aa4953f141c2848a9ea57f014c24d43978c720e5a95ecda70a0235ba95dc5011ae9) (q (ReplayFast.packedGroup 6 0x36724acc4ff1406135c5134957996e135c66a491b91f213742688d2e91f3365c26b8d2291cb1be42de476b94a613fc51a437586ae0c5447289590ed60dd463388f917e6246c4ab49598ed60dd40b68c6711f22fcc27088e512af1b6496692dd12ae48742808cd092af37e46cf48e58e3a1dac59788f88ed70dd436c8c67259a23e45f983690ed6246c4ac88e518be20f48658957030a12741cd90271899255e0b68959039231bc1b28027193923962f188e492371b640b692cd0e2a255a472c6d9259a30d23b5c16d09c230d462685e318be20ec41e90cb0aae246c472901d0ed6311a61acc390a0230d26cfd0110e060ce492d4c679b3e23e41b48c671b5a319c91388f882d705ac1b282649b5b0ce45ef89fe9b431b7c3718df49b3f23e4633833919f7178c2ee8cc498cf23e45f989cb24760da44e891d31399255e7b184750266125437e937491f30dd436c88f9259a255c4a14c4d989a1404633495982da15440db84590a8523e647c8bf306ea1b640b68715062a379c673895903833d8c23a86fd0266426c0e0495b8d8612524acc95714ee0da44ab846f13fa284c53d8a7f17f226ca4abd15111f30dd436c816d09ce23e4966894394a6140451149098dca37ba47cc3151bce0dd40b684e706d21b6438a871b0c8a0d9c1b2826511b7256c4ac894312ae23e446d8bf9121131ee8ee8c7a99ef06142a84cf5870e0f8a64ec45908c23b82624c44d1939302e5a0826097e74ccc1ba4be98b9a390a3b5c6e718911c8e2f185e50bba2daa237c7231c410dd61ab8375146213fc527437597e613fc5f483750ed60da45f98c0b26a60ce42374be986ea0da45f984ff19f61b7c5f48fb498171b6c966919297e70da43b58375181633d41ba8bf319ee0ce49584cf788b605b267acce30dbe3ed42f18cb6981728a436d92cd0a02285a5f9c33918a52fa62f18cba8ed71dac1ba49a59b5614046b8476b8ed60da427f89a514a213fc52785dd09fe2fa48e98c0a97d3177427f82cf1b5229524d2ccfb19ea367c67b476b9462155c1b48da117d22fcc5fb85dd134a192c80884f50ed536866d08a330bba0b3c51b8da98c963b7c8084da199be338c6cfc5dd17bf1b7c7da43a987522f7a6ccc53120710dd618a83749a43006c09f931a97e319248ec437586ea34845f88d1e9a430dd45f883571a4134f686592009a4328d4957816d08b628d49c48369146a337660384ff146a388470e82cf0c9635041d29166980f13fc67c4bf98bbe0b3c32586150d312fc6272816c86eb0dd468f912f02d61c54734864519ce05545f844a7894e13fc95d4bf18de20d9438483350bee3c12253d2a31b5d0dd61b4837506ae129c9578dcc894f05b422d84a697b34e1414844a7873e129c27f872399f230246ef8e1d059e1b9c3259308894f36845fa8ce11ba21b9c3918dac873f4a4c6ea437586ae1c54956837509fe0e7c66e8dcf1b96367428f84a70bbe36743738bf1059e1c9442987ef8e0e1a72253c4ff1a510e7e27f8715255a0e7c3f78d9f0dce147c2398d2b094e367c37387248fdf192c3f785df124f1a5c30ac64b26a213d430a47ef89fe32dc6908bd90dce1c8e28f8d98873f05b46f3892706ca0d9c13243758e2a4ab41ba8ddb19ea36a470b84711a7a0e942ef8c070246122c3f788090af10dd61ba816d0e2a4ab41cf8a510c96281c8e685df1006432c86088290d321c8c373931317f10e7e38a92ad083e15140bc85111b2e335c6d587d126ba192c69185df0d3220a49a8861521961494813839f08090dd638a92ad1bc2386c6058daf19f6387c2388d43074a473440588010fe2122c0918374a257033c2a14d1f9a3e13fc95a4d1fa52e36b2628c2d91d612f7e1d28d1e88ab2f7c397426588ba1154071416d84ca4bd452b835702d9310e0f2914c82db0c540b6826525ea13f49cd8cf326620ce4631416d84ca05b497a8e2284cb0c541324577a4c615da48dcc43203a3142132c3572256246c19c826513e544ae132816d14bd431e37c86d31b77159489544a7909e214486587f51eba129c2bb4d998c960b3c986491b923609944e24c77a5de00da624d0c10a3e1c9248dd33104ca296c48d826518a9246e1ab8dbb189231dc1328ce71bce1c548638d99244226449168f5d1006430492784ff123548b66cc86db0b96178c437922d14b1246e36d891b1b6648b69b893a0a4430cf44f950c784ca29226ccd33d267e36626ddcc4918ee1b7c1328fb50bc6282263bcdbb04ca4cc41b48c769d470eb424d4dbb84ca0da43e74c4984ca05b46248c7498d7015c1df8771806a0862254c771095131269988dba84cb13f41324b2f86720da44ff426586ae0992472cc49203a30e2237d29b202220f48659277187109969d293a304ca23944e1846f0dbe1c54773855325b20ce465d446fa7464e9423789c291cb4e949d18b2f26f5099613288e5274a1b7c19c8cf50aae4b6a597c5052441239613293a508df0da49164265a74a4e8c6f3816d0e2a4e9c38e93a90db223946358c67265e316c991826517fa11bc41d90c1253e319476692ef263d11be94d8c5e84cb1b7c237885104c911be23787c90fea3a8c93084a9165e31940a190c6a7534e8c9bd53a7a7460da463653a589fa05b452944a787d6129a9d1d33127354e860fb8207006d4e7e27e8a28a6a70ce46364dbb9b76) (ReplayFast.packedGroup 6 0x1b5c31c84870e361b24079880716660ddc0c5849b0b060ecc6684b33809e1e341bc821503c6466c04d470186762672243c04f02d2121c0e8878d1305121e0b486d70c721c6c02780f30e02201c05682f10f1a372c66887eb031617c42c184f30f563c143f688c90fae121c11c898a8e0305a436b86390e36013c07980a7042a00c401a8c1b09e623246a5936d038e4d1459987010be21e72599d1a30d7e1b2459984570e6120d641a84c69b9703842324271872a10520b4c16904e2372c73dc1351c37126c70bc6d1064d372e1388169259218e436b8b3b0e361b2438984950996372a6fcc49b1ec61b0c3688479217e078c6f7c3351bcf06cc0aa4ddb8dae2cd436b8d2926cd09c63be827089b3018c01b427184e213646ed82131305376e6ed8de1a69630bc26e8b2c9b3b032c8954909a33224224c1c45b1d11136604589831bc2367426c4de19306022c31c86d71bb6013c69991a30e3536768a988f91b39376e31c86d71cf62cec0b492c91b95375616182349b9730bc5958dafa68e26e26b5c4f31191356e2828c6699d30b1c3484cd5889e0f82659ccb3184931062ae86391ca218b40f28cfe966b0c348154983806a09c401086390abe085407986d7124e0a1459a8d4b188211ec18686fd19ba4d1462386d3067a1f841348982966b00d40108b35042931ee3658e54966b03cc27988dd919239521adc33d133909c60b492c901e618e436b8289014e0d6c38d871308360a6414e8ce911221f843f5893b00120aa402386130fae204c0f0874d11ba09c2599c0dd01c20f8490643eb87d63df21adc0a702d24b2407986390dae00cc2af820f05320d6c38d86c90fda1f8459d935f073233a4448893b0c263cb463d8b2d188e232475d88211ad62cae19c8b2b067a2cd43288b3299a33344357416980a2022c31c86d719aa17c46ad8cab013a07f414e8b931b5e1abc8d186b9076219cc01b80e3109204b40b44daf811618e436b80a7041e0a745c991310d5e3cb428e936c9b3b04ac8694d5b9ab632aa699d0d319f634ca6adccd5014e02746ad8d9c9b5b1bec66486d29b3b17c4232844322fd356e338846496572cac5eb4d0f902e185a643cc8704d2343a616c639050a33fc728431da6420c725a5c505165b2d2c5968c2c8f9f4d643e74d3f866a046c3694d35819a032c1b74cb39c9209a46594d3382560c9a694c6fd23cd33fe316866d04f933f6095803699f70c44189803699ab33546554cef8dbe3ad48084cc9862e332247cc0d911f133a68af871a995701446554ce7896a12b43694ce3819a033c3484cdd93464d1266ac29d0b0618e436b8cc299a3111c2324cc9863200da663c2c50469330e38d915f0d5d31fe50184db14110fd602e83f496b3232438d418f8a36377a0b4c169031d2d3e15f828692af2d3c4ab49fd8a0a141c6ba49278c72249a0e0c1c113f92cee59d8b59177a0cdc68a4c758dfa11f418c86d2986f11cc28f915497f342fc01b812d092d2cae19e83391666175c59544d9988230dc19c8c3718822fe45a7833709b22db2633cbf919c131864ff8a7f06722742620cc41198e338426c8cfe9883310426e84db197931764e1851f1381316e68089ec98b34e4467e8a48989b44846304c3994aa1454523406f80be01ba617c9cf268627f24c0c33d13012fe65c4833718b12f8e0a98e5e848f3ba4125824704823d62089c113022a1b4a5e6c1a906dd2f2e5c4850b16f52f0619b89fe96772cec63f4bbf8baa2dac6ad85d91ac9061e7c581871fc12ea60ed818c969f2ea45a78cfe92af31d4598833d185d249e36b8e7a91f3035c1b748db9092038c04e892a8c2b14cc0a984c8890b1b846f8435b8dae11ba1acc35906b511be31b8e7a8383255c26889ee82d70d5c0b6845b06ea132c242816b038211bc99989cb067233a426b8cc288df0dd426581c122a229da0e0c375099612140b5836903824ccc30a846f11b6135c19c8bc091b70ce45df446f979a135c5e541c186ea132c242816b06d207048a88be308de309461085df124d05ae36c83151bce05ac0b6461591b6185419c8c5d09ae30fa30ac33913a2185462d84d71871236e67d88db0dbe3d7440190c11d3a331426b8cea91b7332426b8cee838305b41ba84cb090a1b6418a8de7038205ae23a86fd1e0e426c0b541c18382313453d41c183820da41678c4d08de29fc5fc864b1a6a4c1c8d841c186ea132c0e091511a2107061ba848511b605b426586d9062a339c6f3871503820dd447c864b06d231342378cc719da177c373851f272923e6265836922a2345246dd333090b0dd42428c4711b61bf424288f9255e47541ba48f98dfa0dd4265914b1b9912161ba88f91346319c26e83691422177468082cf090a13fc8138a552196192c4149210993b3d7440190c11d39319e519836918ce28a430a8a3698cf17741b48ce319ae249e325892691f3236c37e8375099623e463393890dfa4752633d14b17e923e647c837511b61bf41b491d519b923e61ba88db0dfa132c8a58a3491b70dd41b488db17e62cbc47c84d1148e28e4521861513dd23e647c8957146e28cc30ac2cf0c9618549084c4da3fa0dd246dc4cb06d205b48a883151bce236c0b5912e934f13fc69f49a3934e13744d14c47946213745074c35805634825f9c9a709a226a24acc95912352cbe6998d2909ae)))) (q (q (ReplayFast.packedGroup 6 0x9f29b0c4e722a14d761f883f3200d4d662d38234a6a70a2c15482d6a6a316843695347a3921e829a1c71b085230340828466a67f032c06f8466a677007499d533d810e02147d5533b80660efa447c19b111e468216ec2a905b94cce31b8e68a66303ec0ed532f88920e3c1f35323842e09bc990c30d00a60c9a98fc00f002a211a989c9ef037a25b294dc639253549863199260a61b015c10e530984620852983c5c7212d4bd62b283db0b814bae37086510e412fce5f989b2a3bb1b6c8ee52dd8e2618d473452db8c9634f47ae52d987464b3634b8fdb0ae14aee07d81d69d3b213c74e52b78bba0e9426e8579219a486295ac64d1d623f6c9084c418b0e33fc2128c40a563158c2de52afa17e1252335c66b0c51205640a8852a54743047b8529b85ea17fc35747419ee21d0475852978c02425a882c557101215ca851d10521454676155919c914b197422184c2834b06940468103114909ce02c8272a52703fc03081b7234949de04782bd01c50a0e21a8381079907ce141827d03e6189a931c19f028d429631190a4a4c31574314525b81de01c2652c0e7194949560328063249f1b3c3608334a4770c24399522d9d5643348195229a1963aaa910c63d05e21aba90ec6fb21091dfe31b877ea41b16dc663459b8dca166a8cdc6312335482e053838295d71c447854ad995d62b62900c10f034d3bae01a8eea89b31bf469f8335165613628fed20b044d1e563ca874f00da00141124c89810a32228f3c45b0cce105a8c9c2ef05c2038a89ec055226204ea727c6eb1c9d3dd60828378975340e433785f1245126c60818e8a924f19d44d8451d937e0cec4c54487819a033c346416981ba037c346404b82d20824243845b02d2121c10586390bfe07e4493851d00960ecc76f85870d9a126c096883511f200da41ac08b012210c2025c169090e249c28e88f90c72121c02592c902d217fc2c3855f008e1574279851d041648e43fd88351a964d2c1f5cef11eea0fac7c5483583f2161c2af855d2472022c01b804709e62ea2025c169090e147410585ff03f20ebc41a855b00952ea60a8902080971b043668ba909e6330c6a5853907c64d2c6308c590096319a661c151098e3354262483582d217fc0fc8487041614741d78ba9005613cc36b8cc9227a20d46a58cc2a27b44e4857c6fb045e372e0a883349987249c0b481f9090e147410583af17520ebc36b84f30056082c664883507c614e42ff8c61269634d45a08c5918cf42d485783f31f1120d623e86fd02a220d46944c35999234a25d4c0371692023404580c701a22ea228ec5ff0c721b5c72e913d0e36161c21583b3166630d428e4927890e1b5c966448782d208140b489270c7217fc6e58edf0dae4104243919318ce330c6adc55b2271330e36b86390bfe39cc6614c678dae18e4493904102d217fc0fc8487050a372c1058edf1ce623e42708bf9011a034406987f8924f1b5c31c81690bfe372c633892703f2082c76f8d5aa3ab0ce44334d5b82da23e478c8037025a34d46ad51398df608bc97f4c6785ea319a76fc55f0762161a6e5c1691b96346e68d92c89ce707446564dcb8dae18e40b485ff1b96410462091931985335e8ea8ccd0a16335a661ccc31c031c6c12c824d0135378627f850b1221372e17a8e5d18ce1c6c22c871319d136be44184df10e1356e0568da3032a06940ed49098dbe2422699c5b50da534960e88194988318e42ae8e871881346e2ff855b045e30bc1058e7299a306dc1b74c6799a2032c0e680f90695313e69285050a16346a617c6fb0b81255e0e6837882d305a410789569857199c339828697ff06948b54b4b832a064408880789693015409f418fa5d6063c7004b3b88f60e62595c6fd26c112168cc848482d305a44ab8981826a454a4abcdcb03cf30bc6d79347130105a66e5816912ae2cac31c92c900ae156c2f886d717fe1adc0f382150df608c41d78027005a0cd42e085bd25fe054c25d867322720dba596c2131a65255e0b48dcb12ae2cae31c86d720821c6c10990dd1dbe1e8a4abcdcb1bc2255c22d8dcb124e2cac6338c2b16952cae59d8b2d1656142c5a44c2b8a1649546274b4b8a16334a5a4cb491855255e6e589571ab6372c5a589569b1f06540c8812b1b1d47761868ecc9dbf3ba476f51d984d20d32146c2690519475627f92b69d771fac75d87a2a3630ec423b849aa337199c3145193872e106a8b3c6f923cd363e046803693fb27f46c7477d81221df28aac4450a810bee06380d305f5453615a8282a257239499d434b8e360d2c0c84eb581c23ad2890c2b5057618a284dc2b504f940ae3238bd697ff2ffc9644f5981964da2783cce319a12ffe02b8bff07793ba669a82b905f539966718e649d6b033c17d4dcb82d218e436b871b1b961b5c31c871b1d6a07340408ee18f4644d476fc7eb1d7709fc290828b0fc13ad636b8b330e35372e178919e890f31046e5848683cf1b3c0f3936a9b9719ac2208e5099bb06bc8b546b780621ada599c19117b606523bec389006d1c0638089d0890f0e5c20a416982d21df4243804f041e260a3bec6390dae04d438d86c90936084c1d9820f1d11121e3be816901e607fc10786390dae1c6c38982850fc213cc464934519ba311c13489dd09b6275a0b4c1690dae18e438d80f3090e0744599448782d2) (q (ReplayFast.packedGroup 6 0x22a422d88ac90db14242818f6f08b624c23afcd21063e2344983802b003621b4770817902721d7c700863b126a221c2f188709197233c95388ca9c034c1c047887f10e6100c44992a71fd11d7e048808b011a1d7c700902303063ec2770c8d1011602340c8885a90db0c7c015801b027e3b8469088d1260e023c4368fe9910e466c2e5888c9dc30c7c468801b005604fc6909307254e21b6045808d031a21b43c6835710b6224c4318f5310d13806048808b011a1d7c7f44d2191a24c1c44b85e9122617ac045808d03220c7c00d802b0272229c9538f1f10da0d5c449885f10d209a41028862926b0ecc41a48eba60e23ac2f488e091a3234498388970bd221c2489c897260e177444348d191a20344063893503b6075c79089110056380469049119dc2244c27e89109dc3140428389309c031b64063808b003618ec38d90f31dc124d64689307126a2462471c8e70a02238a436c33910d9378600d802d27b6086a49ac935003600b44688f21043924d6468802b0036171c49a8f2103a204e457583770c724a9c22d80d501a600bc00d802d0d5e1a442ad92c9077a08547b19138926b23449838919a3aa21b2468c8d101a2031c0ed81d5263604d448c845b121d24669838919110e177444b491981a2031c46881d5263604d436d8e7f121e034c068863f22320dba487cde11232140448748d1a2a6034406393e103ae04d470088d10c7635a2468d15301a2031c9f081d7026a234498389350bba3c764a084ff124538060168f1d0036234410c86db012238049ef8e54926b24d448fc4ff123d4f7e063808b00364f7a468cf1d018e022c00d820911a23a1431c8e5506ee3aea9f0cf1d27c20ddc9f182090c7223429f1c01b005a08640e880c70b8e4f9c31d8c0b045e3dbc9f153e7a60e4f942ee88af926a140c45753e59282140c45a53e3a60e22c42e588aea7c3031c045801b1caa0ddc9efd0f31d75234698393df11a217a446253dfa60e17ac44b4f1da60e3c8410782011e3a232c2f5894c9e3b3c7498353dd8276363c09f53db85da08729eac08b011a06349ea53d981aa00bc3378b5307bd245628789149a1f18dc38f47a5851a09a468787a4a7af08bc1305307a60e226a9eacf1f10b546a606a80d109ce138c29d4f41803600b48d4821a91df23bc134893c975b3d045d651a98116023c32082a49f531b148d44e93818e3a4a7afc0d501a602440478fa89eaf3d5c3098f5ea5db11d427084c6a5a7080418082609cff023c0468e7e84db20dc136816691b323644aa826911e51e4e046808f0f254a0631f85869c0718f47344cd98e221bcc9764ab399b214245594ae1a5022b82554c5090a0a2b72553caa90a0613fc5534aa9955214346464aab955632542848aa89557140c27e8aaa95ef2bdc2848e0299e34b4c284850319e14a9e047809102c937f607b80aa95f74a9c57d85031bf94b662ef92d884f739d4029827aa7a717144a386269b7314246dc53d18b8a18129e7d0cd1d614f364c385e313254f2e079841d05494f2619d8986a78f0cec4c853c58676264a9e1c4dd13754f060e8855085b30b642b853bf8e9201b23e9cf130fa54ef62158664924f249c5a953b98a6e10ba9dbc4db14b14e0633b86aea63b0b941168260a60719cc4d84c598ce61aba61ccc5918722982472c60f11c909ee13c827b043145862e283290da5422613493029f8f12bc4a3488186da0552211c88114be1b542114d058db20cd40d98d3f1dce0552440d0890db6108e211911889b325c42818a4888474c1432189ad0c6a296c26c88810736108c52e93bf14ae43bc52f85dd1a0a409a26cc4cb1f8e136452f4fc7a60a190c4d6863514b6108c52e93bf14ae43842e38f5d1a0b20343d6836313e642ec134836913b922067e38a5f1412341426cd3b713224efc52b842314ba1774982863514b61bcc388888311023ed43718a3b09b242264e28339270113661178719061a454c0fb8207066a043c98e84d89a0b341426e93b89f8f1bcc8a54e718a1628aa227c01f1ce102c602680b088474f0452f91610ac6296c2b38565207206dc33793bf14ae220c44093bd132217e4970863b0c7a28746bc89ad045e0dac1b485bf05022774227826901c628242f180f91f8e108c84453bda7824ef28b0d16114be4f062fb90e0a2c319bc37993b7132217e48b053bfa60a4efc2ad863f0b0e0ecc60753bf8bea17cc4c893bda76e297a9ddc3b309294ee624a8a2a986b30d401b4ba98c722ea29dbc33d27030d8c4f94d0589ba0c7423a8a2a99074e042bc4bf18ba62fc25e8cbd11a0a09a4641500d833e06640d0900c8e4b067c0cc8f4889531b9c25487249d13013c74453b5852e0bf29d9cf6309c24ec602a8494a75f114c9c253ad85ee08d48cdc56323354eae2e4864d0dca44da9d4c6670a794e9e04782c113614e963a08a7ea37b10f48de53a381ce01c2988c2c1050d407e22183e49feb0e8c2b84feb8c061c3a7dbc1030aa13eb67d6818102f63eda7d6cfad0306407a5d6cbad1f393f9e45b88b9116a4c444584bb39f423fac0be8ff4975b3fc40be8fe68bab17549d18bb3175e17445d64bb38b9617745d953a38bb217942f58e328bab17545b68bb10bbe2eea2eac5d51aca4e462f38e388bab17b42ea5389849201d29c2c2c70d194dae11d8794a6d300bc1df536783e2) (ReplayFast.packedGroup 6 0x440cb80df01ae03447378e6d0d2a3e9c0388fa1021a43c40368f9b0072001458f838721be1be425585890b5a1b4c423906906360abc0dacf991dde3e5a086c10d0e9101c60008f95048606dc7d183fb00ea1d248e881b3035e3e3c7c884a10212498a035c38f00023e5412185c701be3a4488a858900d63e6c01f83f900e21d248c689531f2e06d489341f183e20a1a0dac5630c4616f2035c9471d220e3c06f80cb084a3d6423392511ec6439c2b188e0802300047ca824301be032c0358fa7036e3e8c21d84371f3a3e7c1c7801107f23a447cd84251eb2479c233401180d63e9c05c81b71f4610ec7ce80110e9201d2035c43f00d500468c691d1018600047ca888f0b12254c1128f97002206d47c781a9036e3e4c7d1882f086e127c94941b581be06d47d184371f3e0e3c3118f14911f47440d481b3035e06dc7c98f8f02123e8c4178437093e4cbc7cf477b87f20fcc7cd8f9d0b6e437a2a6c0df019611aa12bc0f101de4f82009c197036606bc0db8f8f0212399c7d14001800208bc0098f35049a09447cc8fa501de04343a4854d27123e6c1f982568ef33e6c12bd0df1f3904368e881b3035e43647c74013800208bc009825704a606cc7c783610eae3e4c7cc83731f4a065c086849f02961de43e3834313ee175c4f4410d9f3204349f943e587ca3e72086c7571f260dcc078810d1622223c3bc85450f8e0d0c4a786ff09e23e82000c1b30ef60002906c5ab046900067c78013032e037479a836701da00047d093f1029644443a7807507f60fc47d2905f1f390d9e0d48f928003004c0008fa703c64832000cf3501da065c9df93f50002000c8e582ad05623e641b38f96a7eb004c0768b9b27e706bc7c853f19f4212840354013846e004c11b877b8196020215ec43d1f4d004e06e93f11f4a3c1400981b31f1d004e9f88fa50b4e3e9c2d58f9d087a3cd4009806b836e3e8a009cf9d094a3e9c2c4819702961dec3ef83d307aa01ac007801323960ab41588f991f2e0d8415e53f184963cd2906c0dd046a169c7d2920d1f3a032c0408f3507e6261a889d11302954efe21e843f08723e747d18fc71f3d0f4e25283d28f1f34a41ef436786ce3bba34ac0590566163442387e3000a4efa114c0670046038c76882a705860ae47cb8f951f32078411482250f321f343c786130d2a3e7a9f7ce851e694fb622883e681fb008c06180b7054e041477b815b088e11047ce8fa71f3e162c1c080fd084e3cd29f5c2a905623e647d38105088e3bda07ec0fd04a602029f4c2c7035226c29f3ce911f3d394e1f083871f3508a6011858f0b1a3e747298fa6801b150c7d1400b8016003411453df810e078483482370476020479a53ad9f4e038421e84391f3a3e7c1ed91270ac63b628eac19b1c013ffe7378e6d023a34a408380330062023424f82c300ca39bc73685af046a08dc9ef8f9702921de48f583c923c61d747318fff01ca1a4c9d68f9923aa4f8e0818f92a7c33e4c3ab8f34a7bf06bc19482c303d60d4c14386211a5245aa9eed1d127b70cbc0a58f8ea7b30fcc7d2534d9e063e529a2c611050d2a5e0098015028e2a5c11247dd8fb61f748889197028e0044112530780c203f407152d387e215247d0416f82f205ba213c3f304960f3c213807488330aac1578f9908323e5a958c4470e5a15242a05293928e3e7a767cb911d9d47ce0328e6f1cda01b401c81e3007e00dc5c88f9aa3ab0dcc16e511f836a0552874c37303893c4621d8f111f452f3e1258072857b0af47378e6d01962f3a86ccb111f21408e04282d49fd3021c8744fc5832e06740cd8fa31f1e11142a484b10a7506fe3ca878b1e0606fc7c781791f8a021c0428f971f22045c77f4fc58fc6211c3a4800522453ec611382d5231a00049df4fab847a08ec7d28f53900a3cd2792d11f044d3c7e21292f89e2310d47cf809125253b862128f9a8d2b112403386950b1a08f41558ed11f2e254c3cc918d0f9a1d2432f861124a210947cd854d16823cd232bc6571f1d3a1e7378e6d0e3538061978f8e9b1f436479a4d7b80461a547cc82b902b534862cb837d087a0f5241fc83f0991168e2d18f24813b02740ca442f81c611142174c7fa68a2ece63f934d09be28aa582d153130b014c09d49418a0635ea49acb050a063832498c0ed037d23a64748a3692531304369491d82a6245e37e84c49227288c4de833913d523ce29a842e91e3015c1e146678cce4ac2475c1af06a923a68f989d0837b26444c281bd12b9238e08e816e91c33a1c1dd48d98e263952468c50d0a1e35ba460c3391181232e2ad866f0de64f642dd48bf88ea4b1a456c1352635228606980c725a51d7e3af84d109b624a23afc91709aa2472011c023115a4c1c4a085e911f9008e3af8023115a4c1c73f88f30bd223b2011c0230ebf22b43af88ea80472344011834711c64a9c2b788ad260e083c46c85eb0412022c046818d114222fc7a988ca804722b4468808b011a140c01181911169008e281875f11a24c1c011808b005e00ac00d802d0bd24f744708135114d239e31f893491c722b448948d9811602340c688b511b23c7a456c8d10ebe21b2455c2690122022c047808d012a3f147d5840302ba23c2454cf11176521b6011808b005e006c016886d115a363c455850109fa22a2456c8e711c613f422d88e89153))) (q (ReplayFast.packedGroup 6 0xf9a006c02b004a000407880e327c6059c7d382790019065e25e8aac801b045c7c8819901e2090c7ce80330e160cbc7ca805d022e3e4404281b50056009400080f101c603943b387ff04863e740068f9f02ce3e9c0cb811b023200cc7378e6d1fd23e5c78a86110c4a197c3698d7b09823e942d483e68487059c7d381970056009400080f101c603941978f95022e3e4404281b50b2e10f40818f9303320b52006c1671f4e065c0158025000203c407180e5065e3e5408b8f91036a10e40068f9d0b2e0b6a006c0f100660f7c006871d02ce3e9c21c802b004a000407880e301ca0cbc7ca805d022e3e440428119036a127c25b8fa3034213ec06287fd0a5900360a882431f3a059c7d38439032e00ac012800101e2038c072832f1f2a045c7c881b500660f9c2c482530019090e0b38fa7065e3e542cb831a82cf065c0158025000203c407180e5065e3e5402e81171f22021408d8119036a00cc7378e6d02ce18441e48f9f08160ccc17b86d30c423e5c0a881e1162e1e443a3864f1522484c13a815f0485102e7368e6f0232046c0b383c91f3e162404c831b1f390f2630f83330da5059e0b380f1023604640198e6f1cda33a42c480991f3a0c6c78a8f9e8637065c0158025000203c407180e5065e3e5408b8f91036a10d416dd02303324f8a129c08503420b520b3c1970056009400080f101c603941978f9500ba045c7c88085023604640da8107006600c47378e6d0e3a1cac39686d31f4606842d68f9f086e13ec06287670ed247143fe919705b6059c2968347093e090c1438b171f2d090e308856308164fb41c08f9c832f00ac00080f1065e3e547d58f99260e065a078c32f1f2a00e40784197847e3cd2078c0f104863e5c21980cf065e3e5408b8f91036a00ac221873b088a3e747d38fa30b2e06847f440f1865e3e5408b8f9100020a9c7d38443088a11047ce8fa31f3e165c27d80f11e6a03bc0768f991f260ddc1fe8fa107e2065c69d40f19f2211047cf84451f4613ec2218fa70eae3e4c0788f9904a6097c2df42539f2a110c7ce8597149900e67d58f99047e00e2121c1171f22090c0d0831a8487110408b8f91010a06d4219832f1f2a017406291c50ed20b6c121810700623e7c1298287068e059c18d42539f3e10cc04281b500ba1da416d86111ca2094c27d831b888a3e8a129c43300660074205840906fe107c1df8f9a848710cc083803108a2114c2268f9d1f463e7c27d81670702094a11ec001047a090c7cc93071e690bde7378e6d05ee3e8c21d84371f3a3e7c9f6869512510bde0008e6f1cda0c6c7ce82f7086a3e7a17bc2f708be11846bc893f0cd21b4c25f8540863712f49f642f78d161a3c30f87290da50a9e012802b0002039474542798232045c019843f087a3e8c7ce84b7155909b62d885b90da5094e2058347268906d61298fa7036a3e741368419020e00ac0008e6f1cda0c6413c85890b5e19e433d86871a52046c7c785431f46194c7cf86230ef63e5a13cc1b51f3a106405f80b7054e041c0188235046e0cbc7c78279049e3cd213cd1a122221d3c03a8f0527b1094e0da8f9d04da106406180b7054e00c432382b1055a3e5c7cc82791f3e0e0417b823504a6095479a8fa50b16109a17bc53d045e18c431b93b506ae09f213cc26d05623e5c31282ad1f32191c0da8f9d0832030c05b8331170616242dd8f530a563acc7cd41b584da10647378e6d036a3e7c17b82791f4d0bde01985b70c3e0c6417b4279836a3e7c224826d05623e5c31280331cde39b418c878e836b106418c832f04f20c6c7d382b1055a06d218dcf8f006616dc9f6847d1ffe048217bcd2927d90a5e1a98f9084f3106473a8401006609e47d385b7079109e6136801d0062191c1588e511f2e09e410e426d883209b47d382b11f2e0ab47cc8b0d052e3a1a136c4470832030c05b82a700660074012802b006200047378e6d01c609b41438f9705523e649838f3505ee16242d385af0b6e3e947ce8dad065e109c125811f1f1e001c5cd8f9085ef1a2c17b823484db00ac1538025083200cc00e8e6f1cda0c6c13687b50d0f16bc699426d80660d1c20c82a7020e000408d811f08fa3e3c78a8f911f3e1ed42c485b71f3a09b43438fa28f6b0da43484419804a3e541598fa70002111c20c477ba7d60abc7ca4695889a16b630f8f1489570c5c96792ee894310f421c8f9d1f3e02440ad416f9f2603947cc819b058a0004122837306d204248d091110e9e01d43bd8fa50b4e3c12084c19b020e000c084816f0e7d0f1e28481c486cf08ec92d41b785763a2a0cbc7571e6a3e5411f8647078e16fc7ca85890eae3cd41f8843d021b035c4a98f9700270ae400940d78f3246343ef8749079e001c039407197063e52035ced11f2d00e620e8f348003000479a80cb1681004621d806b1f3900060d981af1f1e3e440009111162100060088fa5036e3e8c0d781a91f2603b40388f9d00d63e4404280011f2a01740cb8039018901ae21f84371f4e01ac7cf403980023e5406e82af055600e2038c1af1f2202140d48f9301da06dc7d181b31f1e00447d280011f2a065c06e843b094a0fd445d8f99055e004c7cb406b871e44a201ccf971f32004e149826a802300440768366802300047ca824300223e741f980130f6a01d2008c06b1f3e02240008f950486) (q (ReplayFast.packedGroup 6 0xe12001c02304ae3e64000811902b63e741f980b9016e3e3c00184a51f460514032824b1f2a163c06b822680073e3c01182571f32000408c815b1f3a0fcc05c80b5016e000c7d18145088a01947ca823d0b1e2a5c3ee83ce80073e3c01182571f32000408c815b1f3a0fcc05c8003023a0f4c032858f1f29000e1f987db0fbe44443a990fb00062f3a08cc2570231047600080e50046095c7cc81b71f4e056c0718f9d0882030c1c08f9e822f0adc08b8f9d046a1624000837d07da00fc08e8fa7094214ac1e780ed0fbe3e4c3a9837700e61db41258fa4823b019400085a71f4a008c02d4117856e00049068fa50046056a062d16b1f21030e1f98ec080b704140db400d9e6a02e406080c300b60034037c00b005a006c017809100463e7c7d284351f3a1694830405b80ca4d32006cf35001a3e541638fb31e6a050c21980010a9209943b18fa11cc616dc2da85a71f3a4d7421a84a3140a3e7c13884c6801b02e406080c31e05002e0008e6f1cda00ac0128033028e3e740628f91023a047c0058433087a10ec21a8fa71f463e7c78a84150c3e1b4c39481b1058e0992005c0c51f2200347c781b5020e0094015800100163e8c02d811700de3e9c0ac845301c6040c2948f9322063e62037c00b1f46045c0628f91004a090c0a38f9d00de3e542cb800b1f46045c0cf805b001a3e3c0da802500563eac0ab819b0cba3e4a08bc05b00de3e540a38f9d058e3e9c2cb82b9057e3e647cb8fab12a61e643ef8f011a42088a02dc00b1f46051c7ce800d1f1e000424f84a31f42016c0cf80e1220d016e0a38f9d001a3e3c2518fa1093e002c7d180250056016c0cd8f930cba152c07090f880b700347c7849f036a041c0a6805b00de3e540058fa3018a3e440a38f9d036a00942cb811705aa3eac121c5291f31045e0a38f9d00de3e542cb864700163e8c019802500560004043808911163e5c7cf844b1e2a038c6ce8625243d016e0378f9500163e8c0a38f9d00660004070805b010e02247cb8f9f05823c547d385430c4a165c90f888a80b7090c7cc80cd00de3e540068f8f00b606d400e92130e8e094c7d382c11f2e045c58b4253828e3e740da85971f56089a121c06f1f2a051c7ce800d1f1e016c0da82bb056a3e9c7cb8597010e46246bb406f858601ba0a6cfa702b2472a037c00b1f46067c0a38f9d001a3e3c012802b000219742228f9301c6066c07f8f3500de127c25191071f4101be0a38f9d001a3e3c0da8107029a01bc04483ed04473e7c86b8f9a833f0094015800101ca4692005c00b1f2a0b0c0068f8f0346051c7ce84a5018a3e4408f811d036a041c7378e6d033e053404380891f2e3e7c1a991b90c4a077e19886d2833f051c7ce803104ae0a9c0ef8f991f4e162c2c48fa504aa08d2005c19f1f32051c7ce82231f4e165c15c800d1f1e068c25281b5020e077c005814c8447067c7cc800d1f1e068c0a38f9d094a06d408382bb054e088a0cfc00d1f1e068c0a38f9d094a06d40838257033e3e9c111c14d02b300c404380891f2e3e7c0ac86232621067e12b800d1f1e068c0a38f9d094a06d40b3c5971f56055a0acc0c5052d055e3a5931f07a903160ac81571f4e03147ca800d1f1e067c0da802b00020aec1538167260e3c0c79a416782ae111c7d341599f3205640628f95028e3e740068f8f004a00ac000816708663c4407181031e6a20947c941679f32095c121415982b2055e0628f95001a3e3c0cf81471f3a06d42cb843d02ae05dc0b38f3482af051c7ce80c51f2a165c0ef81471f3a10f412140c5828e3e740068f8f020e009401580310002088c06280e504ae3e6415b8ef7036e051411a84411f4e3e8c12a8f9f1f4a162c32940c5810a00347c7819f036a016c0ab8253018a444408391a084a7051c7ce800d1f1e00940158001086610f421d8fa71f460b144d8814501c60c6407f81211e6a11f40b78d9c8447055c0a38f9d001a009401580010586088c18c812108fa090c219843d0876038c7d38fa30e5a3672121c00d1f1e067c04281b5020e472a111c58903bf051c7ce800d1f1e041c012802b00020394071844508823e8c3298f9e82cf0ae415f8f991f2e095c11d8fe8829308fc7ca4147888600746c781671f3200cc1ef847d093e0f840068f8f020e05242578fa30346051c88882570b1200347c781b51cde39b49b58f9504da16dc08e8fa71f2210fc644414982ce3e6412b803307c216241ef81b51f420524888874f26d63e542d58fa507f64e220cbc23b06ce00141114149801a3e3c083849f0291059e15c802b01e300040ad400d801a03c40acc2c71f4d03c600680f102330ae47cc40f1801a03c41618f9481e30034066801d01e2045e11b823b27dd03c612b80f11f4610fc08b81771e69045e0b381171f2202140da81191f3a165c16a411982ce045c7c88085036a0034070811b023200cc0008e6f1cda056442281df1f4a12cc1fd8fa082b305641398589007e394a078c03301e210f40cb8f9c81e3017412b8167001a045c7c88085023604640da80330ece465c07080cd057e3e5c0f0906501e23e720b3c00d01c2033408b8f91023604640da8033004a00ac00080b5018206840cc8fa31f261d743ab8eb905863e9c79a8f991f2a08ec0788f9d237a0fc47d0835f07f903c60008e6f1cda08a425e8fa5221a) (ReplayFast.packedGroup 6 0x3e74221806d00ce000c0098f95055605dc79a823b04ae00040448fe900d5022600180131f2a0aac12b805b1f3e02240bb8f3500b201b40038f9d0476162486f8f9b007e45f2037cfa7000e3e74221806d0006004c7ca81771e6a08ec000822880b7001c7ce838f088601b403381771e6a000c0098f950476095c0008ed11f2e2ab4748858900b6254c9ef8f9b231a00fc3a4836707ee3e842598fc71f1e068c7d1406d800e3e74036806f1f4e10e49f3406f8002001c7ce806700da3e9c21c8f9f190210cc76893ad128d01b60368fa3000e3e74033806f0eb901b60038f9d00ce000421f84371f4e3e7c1638c80800f002c00080070182030a003c0131f2a03f40bb8f35000608ec1558227231a1d243cc87cd0fbe03c412b815900223e9c33083f11f42002c000806d000e3f141ea8f93093e05547c781a31f46111454d81ab0d261c7433140f180160004061c0c3070a03c207ec59701f903c60618063021210d421d8f9f01e23e8a084c00300263e5415581771e6a08ec12b815702ce03f62c780111f4d03c622281771e6a000464080f107da4b4c770846481e3000c0098f95055605dc79a823b04ae46f47d380110582163c7cb89530f3246343ef874907a2001c1b340c38006004c7ca81770231004e161801280b7016c8cd8f1e8027019400181771e6a00046408f9f01863e74122801281870194000844301c600bc0118fa50b56011a009c065000210040098fa3088a49dc0718f97004600447d386130186008c7d2844502ee3cd423592d304a22312061c02300223e94353862b04a2233a009c00302ee3cd400983f31f4a00447d38109055a10d4044825702ee3cd402c9213241e030c41b8e00802710d404480650006095c0bb8f3500263e940088fa7055a042460f80c38b123c12009c3810006095c0bb8f350002008c07184471f4e030c3ef87532711000e7cc80031f4a1ab400984431cda39bc078401380063e947378e6d00261ab4078c071016b0ae41354071a192119a02dc42508cd004e00180b501c23e940bb8f351cde004c02d879705fe1aa472a823f1f2a085c9368b8280b70a7c74340139f3a000c02d80b50866038406d80d51f4a000400886ad028a11047d382ff1f463e7c14480711f2a004c7cb8613104501c61c0807107aa1f6c888810927b501c62528070816b096c7d24071816a3e3a02dc0031f4a096c02d8f950b12000c7d2807101e23e9c2cb8f9d1d221ab475e90df07060bf2078c6a305760c0a038c0031f4a1ab403882b905fd01c6001805b1f2a0b842c4800100223e9c2cb8f9d0886056c01783e080b716245c14003800616240388003004600042c6858f1f4e3e7415d8e4c8007000c0bb8f3500ce3e741f989010006019c03280630b8e3ea4941400382ee3cd4125805b1f4e008c00080031f2a047415c80e28007008c0008ef7086603c47ce8441088a03f47cf8fa302ee3cd404483f30212000c60f40f1856e008c0784003865e000a0b7c1ed04690476159802302ee3cd400080e1086604740ac815b1f3905661f98660823b05dc79a91fd0239016e011800100b5053612b90e88297002c0008154828f06747c941098346380206bcf971f320aa404391d504ae002c161832f06620ca406b8f8f23da0dcc08491f310be08bc4464109886600043a4874f23a21e2c8d0814b038a042424f85450a320da42a08fa2821b08bc7cc8373048a475412b800b0002023c086832f06620ca47c791f313ee1d241ab91d102124682086c22d01af0dcc12291d50372095c005832f06620ca47c78edd23d61f1c1a180d71f2e4f548f987490e9e47443c58b111262443c7c840d78b120dcc12b82dd0ba23c147d240b785561cd43a3819680bb0fc41fb87788023035c7cc8fa50d42111c000805d018e0324066810301fe3e4c79a80b71f2a04344128f8f00223e5c0a3819d1f4612c49584147848a0dcc12b81471f3600fc891873f0e9e1e2c1e341478556095c0f2824500b20dcc00580570efa00dc7cf838701123e7421a8fb1230e1624144868f06d209f2008c0d71f323e9402e81031f2603fc79a84470d4202dc7ca88251f1e0434155824500b2095c043800b18463e8c008819d2375043622386a100ba040c07f8f35016e3e547cc82451f42051c0868f96828f017408180ff1f42111c3508f35016e3e547cc8245019a051c2c485a51f3a0fc48ce8011086a3e8c7cf86231d91051e7d08f351f263e641b9868f21de183430281f9040a160c13e8f9b06ba0fdc4f440b7819a169c347816f1c0101767cc86a1088e000402e82c7029a038c0478f97028e3e542d3868f0d1643bc05b414d9f4201840338f351f3a0fc4437414784723e84086cb170472095c8c68749100a3cd403a83f707e23e6c7ce80b9870e44a202ec6a1088e11ac2338f99000215242a78fa31f2600440ce810d1f2a01742c48147058e1a2c05c80e2828f018403181198cae3cd2086c001058a169c128904480bb0dcc12b800100ba0aac11c93df037e3e5c79a808f0582018407140d79f4a1a842238e6f1cda041406b858904be169c2d28f351f2a3e74233846b021a3e842a4854f1f463e4c00880ed0a564d0c7cd410d847e0fc48128f9b084a3e7c21a810c81af3e942238105085a1a847378e6d0eea119a05cd2a71f06139c30240b7a54e181205ac00b0002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1daa1e3c31725dd0e3e2f19244870b34bc6a1851b1a710e0607a866486cf014c8a7406f80c6023c0f2810f00a600dc15f8b0903661dcc1a7806f02a90d76361873c86a71b0436786c702950d1e099812d1b750d0e91b89f88667191c987431b8c7a456a17bc2bd02d90b96179895685bb190c8ad42db88a61a3216ac51f11990b1606183be857b190c820400b888e002a15ac6ed22950ace36c8348855f11dc0618ea2855b0e8c00a42a98be6425a153cfb708cd0a5e2b98f6b04a50a1e1438e430ca2391a143c64b0c9a38fa13cce451c96192472442758df2131a139c6f711020cd2138c5630ace0a1a135c55523fe205481742578c9634f4813406b8c9a01aa12acc4d099e28aa111c4930445094e184832282df0cd4161816e8493139c387424388ee11e4869423d861a376a11dc635208108a686587bb0d6615ca113c7430e4d089609984932629007e061856d2286007c09c41bf8de614d4341872e836f06dc0df8b768447015491983c083db00f41ef41eb803e00c409d41bf96ba06dc1d08b64837304c40958dba836f45b45ae41b592ea28bc09289c88363192c9c541ab886e3b4a0cfc053009e064a0cec2692669065e08a922482ef161c752855f2471059e18691dd18ed057e088817082b73efc210904882b3013492f415781ea053602680aa829700f41f14149831e38c2002c0051d4205242f185d71c6505267508e390ade3a845f44015802a178c96a4147806a09f414282c1223905165ec8572823b38347028e06823311d423b9138822f18c49d4919b21c641b2086c7131d3104261729380820319b432a40fd876a126a072c0c501ca1b842118dfa818b03940628b530dc628e2078c56507b616ea062c0c501cb1b7c52a40c581ca03c407e866f018a108c527868502020424496836306da23d447b826519ad042608086e306c63392080c10106d2276a080c6470d621a5c41488190c2e09a419e83391386263c10089aa81fb1b8452640f18dc2008c07880c50cde19dc33a8dfb126e0db43b040f18dc217a469d8d390dba171c2ee80fd06da03c207ed077126503c634186850bd2008c37180e308ba3464697892d0a16348a072c6e30dc219e4340867f127237ec49b8dd9125a369c1b680e30dc2117406bc50b1af903164908dfe818700cc010813881834edc51740bf8a2a37d205dcdd90a3637ea05bcdff1bba387a04eca17143a136c511408986762732043c6d71fc5021606e823480eb158c2ae860480df15a4595406d8c7a190c233406b8b921554966400780ca001a02ec2af1fd1016e23a93ba80b31c543888b1d06dd00e6134908e802b178c2bc401395c214346dc4011806e42fc751400fa5324aca006c6490ab21e92005c2c71de900167728ec522d23592001c6890d1e1134316400180723e5400980031f1e05dc79a8015000a0004072800b001e3e6415682a9001a3e9c7cb8f9d002207ac1f9938900b21d246098f9080b33bfc04e8eb6802705dc79a80130291003600282ad1f4e0aac7ca80bf0002039406780c702ee3cd40058e6f1cda16dc194833126e6127c8f993dd0e910016002800d1f2a00e60018f8f000205dc79a8103020a3e4c4128f98801b000401c800d049a4f8c0bb8f35021a035a006c001019a00347ce905f1f4a00e40f181771e6a08d42db8fa7277e3e841fd8986801b000c7c78177087a10ec7d3800d1f4500e60f18001019a05dc79a8237046a003c7cc82491f4a417c2d382bd1f39004e00080cd03c608dc11a86fb0192031c0bb8f35001639bc73683291d9e09147cd81171f31001600080c9018e05dc79a800b1cde39b40028f95002608dc1948331048a3e640f18007022e3e6a009c05b002500560818000802700147ca801300063e3c00080e502ee3cd402c91e8802739bc7368087010a3e5c7c881eb06a63adc3aa91b8800b00e40018f8f00020054009800480b700040018f8f0027066c9f1400580263e6401c80031f1e000407280cf02ee3cd402c87e3242645f41fa87490e8e001424f8075044a0f2c2c483e4802b000c7c7800101ca05dc79a80bb1145004e0018f8f000203940bb8f3502023e4c0cd8f02801f0414000400783c63b3a001c001020a052c0018f9d09663e847cc832f1f2a0aac0bb8f3504760004072800f000e01743c585890f29003e0bb8f351f320cbc7ca80b70f12001e0a580031f3a12f47d184b31f423e6400081031f2606742a3814c80073e641978f95055605dc79a823b0296127c00387491e26463400180fd044a00541e84003800e1d247cc832f1f2a0aac0a5849f02ee3cd41f88fa101fa12c40018fa2800f05dc79a8f99065e3e5411d814b093e000407280071f4612c47d083f100e9001e15581771e6a08ec000843b000e06749f140078002039407e8156800710ec789800101ca05dc79a805907aa003c08181470fc5000600180071f3a019c22180010022008c3fb4003800e3e74221806702ee3cd400180131f2a08ec0008ed11f2e016c59e87e680b7001c7ce844300d616241f0837b00b63e7c7d3800100ce3b447cb861300de3e940368e6f1cda101c20f8e7708cd01ae02d8f9f1f4e001c7ce84430002019c0358ed11f2e184c0098f9503c201b400182ab02ee3cd411d800b12a61e443cc864f15221f3413a865f068e1a4c233841f0812057c062406b800e) (ReplayFast.packedGroup 6 0x40600c810090c30064640485d80323b3a008c019002110be00c842e90b300646d645618032158242bc01923dd212600c8ba8908f0064957484580324c0a41cc019124d20de00c9192905f00644d8482580322292411c0191bf1206e00c8b2c847b006411e435980320d623ffc01917f11ff600c8cfa84cb006413247f7803233223f3c01911b51f8e00c927c8fbf006491e4401803210023eec0191d711cc600c87308fb7006442441278032049a3b7c0190edd1f3600c91448f8f006486940e38032038a01bc019006d1ed600c90be8f4b18f41fa4799903220423cbc56924951e5615e823b02d51e4627f850b1a311e3e286850b1575115600c86f706da11523c5c6db02191df615887e28ef715543748c508ef3190c88c41a58032029c757920b034a064a3b9c6db061a07b23b4c337130d1d9e27f85051a711d8e388874a8ec31c443ae473f8e7e280a3aac6d521911c8e3918f5c8ea709a4985473f89fe281a165d1ab05961c8e391880c8b67100c40d455980624de21f2c6d902190eae3199040875334b41d48d5486fb1b4c059c0190165036e00c93a081b32ffc0ca40c9875a1252033c019026233f2014d2190bd23b6a013c10f02a9006601480190ea6009a032c55917e1009e8a880198032009c1f2401980521b6444c80192346036c26580d926860a52014c02910e9009e1b19255004d00a627f887c804f0f9403285b300320bd403387630df6171461786470b8e4572012c37d0755006600c83e50a46426200cc0c9004e009400c873f027200a239fc8750a1a2162064c5b323461b6c99c8e77041203222d9c02710b9018e31a8e5480c3155492e402980c21b64032806310ba454c130802906ba126a014d1a3005200642c183bf21261c6a06cc86f09ae21e2064d21d0c09009e11b91a300ca018400c80270192091c2d9871b0b021d8430740c9846e468c06c80c90032009c3aa873f1ca91d5611b87548ec7226444a889d242e22223b0d1a30032009c3aa874b04311cfe14f873f05fd1d5600c80270eaa08523aec63b1ca91d663738c9c8eab468c00c80270b66433a39fcf0b0431196e86685c28cb319249ab4601826a12722c9c64726ad149e3208e6887cb0f943aa860110d6226484286f70dba487419e84cb0db621bc444889d10ba175c90b8209112a2214086873e87cb1d54300886b2346019c032806300c20d7492a908507ca487437b8899067a21bc42b88791112422c44e885d09ae175c7be9067202e08041048bd719de2184442865b0cb2164c29391ed107205123aac86510d6180419c88988c03430c378806300ca0d7484b925515b623e419a830710de43bc2e3909909ca139c83e86010bf62224442887910ea11c43748555074a0b623a9c4e721311d2e31e8e548e9315542e485708e8701549ad473f8e0620f48658fb51d5625422edc73f0bb638d42f38d5c8bb7176c2e78d548e7f2db45d885cd17691cf682e823f1ecd1cee12893d08e57189c31682c126cd07c615f81f08e5318fc1d990f68e4f047c6d147258db2352c79447238f5a0a3238ec71d0e4645d46a985ef175d1c7638e8d6527222eea38ed17122ea17845b644a58a0a4df21e9c41d19360de2127c24f1095068e0d184a522260f4a385c8b3116a192c45c46bb81a239fc1b746b38dfa131c81086c90da21a520adc15b20a11a9e16582d318411a8e85f849a8d2b2cac61a46878dc63ed21cac39523b919de5dd8b27059e2d5a33ac49121fd19b69f485508cc31984662466593f60ce44e646639be60f2c72146619aca0ce461f465f8e4a3d340cd8f468cbb47dc715465789a228ca1a8c1af06a2238a32ac5170a2a34da327d0ab20f6184c85345378a6e43f2145c50f0a162af20c0d2670a1a4a32092cc11184230943a08c1681d725e409289cc80830104075828b021606043ac4625820a11aa143c31d142509e614382788c3f11dc23c93a08c2f17342aa8ff48c2b1bd41c384b707c1184666480370ad63b9a2e0c01b26d116e61f08be28a6714cc48e45b5858e0dba2d7c6cf0d9a16b60a881208b5326dc4f2458f8bca17bc65f458d96a2178c5a3458b9572140c67c45478a0627c229bccd520410b0e161835c8a57034c664852a8a5b07d410180368a571bf48c740e781ce3cc20eacfb703aa1542294ca3512f604944e74519a1823bf227dcab30a1a141455b44c1898227d2267c9fb13320cdc4e643438686296a260c993066e271a25fca69097b271c19c89f483e31b1435e86cb0da207c225bc5371dad12be33c8ed88877063c71042f784760bda135c5c904d50f4e21d83d289471b9c94444a18be2232a242c6d9117d114e075935282d715bc0b543758ade0dd21a9c6bb06a503162a280c481e31be4078444d8532310a225d19f1d7510fe39693ae88731c4c999443780764e8a21ac6f925e910b622690a4884f1c7448443d18dfe0f420abc18b02ad10963198ea488431bd49dc408381064cf220cc4752765102e38987110d7e1b1c34485c1081311449c2400b8e2606a408182c718921cdc8d1800b00463c8c0468ec30e22436c79784fb0e2a44d4784808b0e2e4e9c152852111de3bea07cc0f9277910060178eea87fb0c6469f43fb8c6233fa1fbc6ed23ad0fd679f92e087e3007468543e58db62cd21eac91911350f4636f8484879f1bf430a43c992b2)) (q (ReplayFast.packedGroup 6 0x2cb6011929b1eb2111c5a287e2953f0ce454f47778eee435258fd26905492c768a9812f0f8d117e18a8879000e117c1048b0da2f22be62eb8ae193920ce44fb445f8416171c011845f21e64c7454dc36101fd21e60038807900e17642f78a0c900f261c2eb89948f9b0ecc74d93ba8d731f1c2af823c8a6f18e48ad44c38dae2d621dec879244105ee3a28334822f157c29b40ff88be115c07140078dfe0c5431c80230b8e1bec964855b00ae001c278831d01fe3b7c97f8231049e23244f240ff800e1bfc18a86392592045c18e84f101fe015c36b80230b8e346c72d913121ba23240b381e6822f001c37f831501fe4b2402b855b0df6012c36b80230b8e0ecc1d784e91a964bfc3fb91390462093c01b88c90a72044c765811f03b230e482a9005207606f40bd85ef12cd001e37f831501fe4b2402b855b0df618e42e38ac1000e130c9688d3508c9001e07f92c900ae008c1d983af0fee13cc63f80070e2a232469a8b40800f156c37d86d70046171c00340ffa592015c2ad86fb0b1218e401185c701fe1f341de8edf25fe08c412789e5006e045c29c92f90d72224408388cd07be0cbc40986530f5d0ef63e692c900ae1bec31c85c7077a396c2748d4b070e41d412788c906523b2a3e6d2c90ab61bec2e383b3075e13a46a592ff049e16de4648f0a81ff4b2402b855b0df618e436b80230b8e2b0457084c31dbe11d442c83610f9a2a6c07f880689871bec1de8e5b09e610d407883db0b6e130a570d2c9076613cc63f8ae111922c6c5a04ae180464b2402b83af0fee1b5c2ad85c70df6001e7658c75000e254419a4adda286044a254c4a914792af651784d1147d2aee28285071add04262e3863b0212008c1b6842108be038a527d14318e9229601a884580420862351cda50a062b722f2cac9257917764b9850d24e1172e00e80ac862b0c542e58a630bae282a2e5c5cb0bc628321c7c38f0d460e3c4528b6483e707cc315458d90f20de218ac58d06c217742c68a4f062a2f8442285e50bba1bec2c683151576211601185c7244221143c645e5957a1792560c67107ba16ea55ec6fb0046171c36d830d2642462c991886b066a16f4617835f12a219c404c80e30f9a201e403844a957717941868ab7a6462752559c7b50da52a6e01185c70f9a31640714a9786c2038a549c5050a162dd2527c31522a617964e385e30bca261a4e3d3c5138d27e604d844a93cb1b643da885884e30afc13849db86d6038a200c0210801275619a89bb861a05540878326936f1b342b288f9092d26c6541850316c125e626b898c91f304dc47c49598d9a0d1c24b49578d9a15942c791be92a713fc2828c948b1b0c542c6833d279924de36685b1099124c60339152924f10644a945b78b6e09d40a98e3c8b1f4ec424b458d8b1e163218ac5dd0b8e24dc2ee8931124e08bc2e3830d062a19bc81c91770b7d1e4626e879092a70efc14a49518d9a12ec617493f86ce126a498c5dd126224fc4938315845e1bec2e38314929f291c2688a36927f171c49bc2f527ae24ce3ab8cac926308bc37d85c70cde40e4494c5bd0b7e159474149278dfe4d2c2f184bc9243238c19a4315861a0c5419a8d35036605cc605491d8a1a49fa47bc26f1195177647b85dd0bc6284248cc9211b4124268258cea8c231c4c3084901960a07ac0a886b2912b14c444a48f791ee299a47cc12f006d23de2f48a0a8953134451641438a3e11cc19a8143095123d628684ff15d923be342868301c5238e1b0815491b704b400c4315840e080436d83150e2a008c2e386fb045e0cd41f880db10d600f461748cf861a454c8f280da91970ff46f748c59552143457c48bf832e4b1a45dc47b10c9228e0e9888b85e60de2440c30f040e44bc73a8875822204ea3c7c7b501910a2e3c7828a8ef7138414a4769870a145c28f8d308e8709a48e7405180a2029c3a1473f83a23d4443a93c08dd71c4c031467d8e26390233dc67b0cfa038a224c67b209e112429e42cb86c60da4440873f0ef622ec50588bf11460b2c217c76913d10b2e8a88981212e138c2fb842f1116275437588c50a122a4c56082cb157d1bae5b18509150510be37586691d3e49d41b6836b085d23165ee8d450596351a45fc77b24e622023b4c769137522ee39f888f11030d8c44048b580ae1ed20b8c171225d22ce388831a91471c4439f831b0ef522069a58881114522962ec8d4e91471cfc4c08966913b200c40b938a913311d443248958cda1cba442c6f310d61b4a3bdc77b1103140c503477b8ef6259a43ec49b08f211dc10681fb006d0bae16f82eb01c51d0e24b847901b303640c94051892e127423c8477077e1d0c02880d88ef70d8c1b489e914221cfc4408a0b13aa21f4184833703de261c50291af141a1dec2398a0690fb21f444288810e7e223e27390ee8e871d0c1df488b997a13f465d4889996a141c65e4885a65a30ea440c87d26950466366811890fb260439f46a38bca172c5b34171a31605c2145c28b1a2d10be29d80cf085d006600c86a28d670064359466d803219b234ac0190d29184600c861086cf00641b3461f8032187a296c0190a5914ae00c852a84870064121434780320d1a43cc01927d121d600c8eac90df006493c4225803208920cbc019032d21ae00c8dba90cb006486341b9803206e20b3c01902cd) (q (ReplayFast.packedGroup 6 0x81c0fb8ae38ffa019c1934aa995522b8c2858ad4955314342878d74930b4994286926e91a30c9c8c589848e5323442868728918b2aa44628db095a314042838dfa959b1b5c31c911900952a3607a82a4950b04d48d88a85092d269e7b180c3124d24fe49f8ad10a022bca49fc50f0a06360248ec55b0d49226636c88989113008c39648398ffa1a1647c83268d072bb42808acc8ba335c42878ade88bf143427f8af287bf14342858ad0862b1afc72a416989ba28b20a7c4ff19e504260f18234800f0c541ef8205000e0f7c18a85d102d1001e22f83df062a07e4011820b0f6a082408480070e221b5c37f85c70ab64c3c89c814f0d4a44cc34286830066494c00c84f101861f6c66e8e89032105a6104800706c605a222fc3df062a082422f4661845a302a22fc0070cc20d8c586416988be05a2403d39317d51cb623080e28d5f0ebc940466187be0c5410483150ab6001c37b866102120f7c117930f00461a0c2e388490dfe17ac27792810e5a0a9a330c023000e0c5442483df0b8e1bdc11790750ab61c4436b83fd150e0e1c94083630cc20ce46228c328cc322242f48ac88c2b044c09d43df800e17441b183df067a24fa2f7c04f00a606522f5c55b20ea0e1c97f43df8bd617a41ef45d1800e2bac18a43b9923a4a145504109821217bc18a85d1077208240b44109862a17441dc800706da0424357820925cd17be18a85d1000e1c4436b80230b8e156c1178c750bdd174640383b9000e1c4418a86d70046156c4248c750d722cda204c6cf02dd0ee620483150ba20ee401180070e220ec43fb857f1dcd102618a89a70812001c37b87110dae008c2e886610a6218548f181f9150e217423d832b1cbd1abe01184611071198620486af0cc121be23e8b348d5f001c4d381091ad1174618a89a7000e0d8c20486af08bf0c7c19c845f0ba217a466046af8046171c31c836d08424354105886f0abe158435780470e5a478a4d3c409100d053e1d8814e8d4b0ecc9404409862a1b5c00387110ab631d401185c7081208bc2f7c435150d17ae1ef85ef16a9175e36b863f2231102618a8023000e212419c833b06c61a920b4cb5d0ba230f2003ca8d081217a42e885d70bd60c542e380070762356c5064007862a001c2f585d7081217442f48a8d141a171c21286d700461bec2ad822f261e046489c90750816121c0b483c700420f6407180190576269a204c00716a2001c18a85c70bd6102401184250bae18cc76f871303f2053c5374ac188f22a1a204c409000e2d5a4d3c84127ad175e4d385d70bd2280a4d3c5d7134e2d842f485d11581269e2eb840916b5175e4d385d7000e28424d3c9a716c2001c5374b61862a171c21285eb0aba2a3437d822f20ea0e1c89c49a7800e10245b08b630bae001c4d34b63800e13fc7084b619b8a175c69544098bd6001c18a85c70df608bc987840920e92d7663c85d7187d2d661748522951b0c5400385eb151a2d645adc5e922f52d662f58315000e2a345abca6f16a3175c5084b47a682297255dcabb1b0e142c6d94ac9959236dc2838d70959314146c546618cc217442f48d27158313fc69d46618cc2175c9c18d488cc31294713445f8dfe19842eb845e951b1b5c2e3855b045e4c3c21a840b18ea008c543c1f9041600da542c4790f8d261e27f850b1b0117ae00389870bd624fa4c3c9990bde28423b7c76f0aa124fe8a4898691a32dc42878a868e53142c54246a587be17a45aa45d9a5021ca42c6c6c10d9e1b1c36686d702de043c6f342b7856e460222fcd0718f10f7e5a385eb1989053e2ad83b913c903e691789be800f0c540a78205062a001c07c814f08b618e42c686ff00961184055880708b2118431c858d0046171c0fe87b51dbe1fdc2ad8ecb08be038c8cf87770d4a0f7c8bf458d803a0ee449f414f862a1b5c0868315000e03e423084590bb218e42e38edf0b1a082c01181f90f6a234401b87f7151a43cc560814f035e0482560c0230b8e19c255fc5030a1e35f2546c5c708b2116c20d8ef919d21abc5c1809b22b52a0e11680e291a31b5c01185c70ab644e442c877700b11766003845b0dfe0c5402580af01f223445468a830a1e2d6c2ec8d1c95072a0c2ec8abe927f171c76f86d70046161c36686c70d8224fa468c45908c218e42e38edf00461bec964855b00ae45bc22f80e30eee0f7c97f917f04621a9422589e48eef11d427085328ce34c7407140f9862a001c37f804b01f219c422d8ac88b1b008c17a858d253519c62e386fb2592156c1178d1b075e2b0497f40f98dfe0c5402580070ce2116c46883150c72171c72d81fd0dae4b242ad8777070e494c8bf8c2b16a203e41524b51862a171c96483870d4a45fa338c6ff062a012c003867116a22342546c5ef0bae2a342878b7891a30a2c2f785d711a22a325a8c45b000d19c636b80230b8e1bec964805716a200cc1d7838b070e45cc7f6925320ea45fc0b3824f0ce2112c89a8ee906c21f8a5a8c55b0b8e116c3bb4ac985162b242eb92bc9583171c2ad845f0dfa2b0431c802308b6118472d877701c60f6c1e74b3d8dae1c4c2ae8c74965b30e457ccfdf1f124064652903a90f33c3c66386288ce705440b745bd867a257222fc6fb0ce608cc2de4007862a21e4104831508be21e45969179062a001c22f8879165a2be259ac6fd1985) (ReplayFast.packedGroup 6 0x2fa563c64b0c9237c205fce7f061e39d41f88ac6816f02fc05b4ab7861a0d8455b4bb7861a1bc41af8361021227525d8c20903ee2b421f8c6cf0aca0fc25d7d153160a1bec08945ed8bda174c5da47998a1a13fc4b7419d80ca1e640ce4ba9a3f2359a5cdc50d09fe2bd23e6c7cd16db189490a8378816f3794717851f016d02fe6ee80bf016d1f961e587e496ab0c9c02981dc8b6316c419a4b518402083c3074adfa22e4852568d0970de20c34990821906c209444ea4ac7891e1b4a558d1851ac511562988454934b36ac2818ade930f261c4d2487190f6135c4384aa395a235f427e8d869543239c1d9863f236248e4027801903fa344a54cc9bd0a02270a54aca950a1e140454c4a95952a140c5f34a858dc603142818501158d23d65428ccd0a062ac23e8c7d1154613fc55047d18a1a140c62946a3992e13fc648414f829e336a288c8f50d45101628887d108092a2e545850317312b96766886b10b12b7622e80a895ab022c06380d3157b0c0c1524ab584220062559c63d011e022c6f082a4950b143c2808ab494372db49bf8cce93d3192c34b49d98aae0b624dbc34f0f8d25b63fe832692d325a426b8a190a0228e24b4ca010a02281a4b3c9670a1e140c50d496792de14044b4494d912a25824a4cae50a06375a49bc96d09ae259a494c9bf09b62712491c55b0909026604c84c8923339ec45683b110351586099812d0ac1233e56e813a81d703ac51948958a06270a436c973248627d2412c0e110491ff636887fc822f156c08b48498d8224da2edc6f511290e3e1c785da8d5f22b45424675871619d225bc6f5096d12862508848869f157c35741f1869e07c2432c4771d45215e31c8c40844b123c112427f8e2a215a037c27f00dd059e36d8166904b035441243599cfe0d620bbc63f02ed1a1655e8a7084874a9c12140658dd20192337c9ed09ba27a2336c9d709a2276208dc201023516fe365915a87872e4402a83c28b471bcc3888ab28ae31b6c10693748237082408d85f90ae2454c17a8cad176e4f5a2b8c11b061a1bec1178335036601645d486fb045e17e433790390b7e45dc494456789ae27ba21fc6db08ea3d8c20c812f10c9108e06380d103b621b21f8c5670d09046e21186ff0df60c3411783350366046c1af89bb07e215c458285a309e610fc49185051291168e7a8826516a915c618686fb045e0cd40d989bb130215c427093e5087d15c618686fb045e0cd40d989bb13020d8c00388a10ae22bec36f8bd71f6a191c4a688ce8ae30c3437d822f066a06cc4dd84cb1b5e10fa08dc30d0df608bc19a81b308461b6c00380590b4605544658031005600cc08d85530ae22d4432b891925ae299a2b8c6ff136e132c27889190e0620f4865857114cd168e18686fb045e0cd40d980590db64dc45d78b5115aa1b6c18686fb045e0cd40d9805926e205445a985310b463c743364b5197362d425d7c6fb061a08bc19a81b300b234142b28151112e036a528ca5109fa2972559c86b156524f626e8a329173159492546bb81a61aea2dac5b50b891a1e0038d631aae1a1c69b4423861a1bec11783350366108c00388b9175e0d5c4dd83f1043e2ec45eb91d319de191c66e88cf012224f427a8016919f4c8411786fb119e21ac1ed85c497630c3437d822f066a06cc4dd86df000e132c21f8893193a221a21fc1f72642454c0cb93210df608bc467886b07b6402c21f924095ab0c3437d822f066a06cc02c86db02a24dc456a8e7f01b52b5618686fb045e0cd40d9805906de034c5b848b9861a1bec117833503662ebc1af89bb07e22ec45e788b9160a1f3c2538f5104c922e637d822f08ea260445084e1092a0e6c49a8015018a140c28088b915aa0eb44674bcf89ba137c51b8a611dc625f64be850314a92ec61ab821f045e1bec6b1890d17ca322c4678b7104d210d412e87e0975f0c3437d822f066a06cc02c8ba9975e39fc5d44baf861a1bec1178335036601641b780d3175326ec5b8c30d0df608bc19a86db160305449b880da95ef4e747164ad79b8213fc706491f9f76216a450caf709fa140c58045718aa615942b3857111f24b2a3e4c4d709ba2b5c2818d968847108c117830d0de60db44ea4423861a1bcc1178363066a0b2c38886db000e05449b8842316a624b43238b710b46225434b88291056432c3e492190d6203142b9891e8b471b6c25685a301b6006c06390f311412dc616584dd16e221dc5754b9b9e322baa211c6db061a1c449b8822f0de60cd40a880db08462de627e887e96ef22b457583ad1cf52dc616584dd12d51ff618888f901fa1ff25b3d08f1cae41c2020c041213d254e4038b67254a09a44a94b6796ce09a464684fd191d2db69bf8db096cf4bf46da4af1946e14344be4acf96ce2bc42808ace96cf140c2878d7e96c7244424a849d16c311dc47c47278e2e1b4c089872696bb08040b64b5b94ae14244b94a9395262e042838b7096af11dc3e34b5583a2148c57582e905e600cc0108645015a39547968190928317bc182c29d06091f362228447206d1a0e341850f1281195e32b8a428ba318fc3e643df87be17425a8cb5115be14246db4b518a0a143457e481f903e2d4a28bd2a91ada14046d240bb8176145c6f14171861e05c259bd16f089505061a881af02820c9a586cc45269d2bb66438bd495d7)))) (q (q (ReplayFast.packedGroup 6 0x126201dc29f05e2083c01c82010c1e1bb48a5803b09262fe4193403b853e1b6c88c8bc500720bc414f820f0402183c14981fb0dda452c17082f122a61cf496f812f091e446c90685a702ea39a41cc87a10f721ec43d1893b11f205f4385403996d600e436d810d007200ec104820703ee08040f881830dd60a2a0f8c3bb07820e2431a911d006615a431682c10689060e01d82090562060c80f81f106f2153c1d583c90c0a0faa1d5c03b04022ec2158c0390e26158c158434584fa04ec73a41f18306059656f837881db03b41a28b190cbd03b60b2888107e603b4806902c82cb0fe40b241838076096c12681f704120ba417a823706e20c7c84b83570e7a13bc1e4800521362d9a0b2c3ed209a40d42c88fd4812f3bcc317403b909600e436d810d007600e418786db1cea014c09d811106aa0eac13d4055800618a201dc039007618cc46c403b80aa07c41e4803b09de1c747c58075048a0ddc84f403b80760de402a8039084a18cc2ae8eef02ca1bac470403b88562d9402a81f107921c747c5905706f2406c0cd8371178a3f8401d85b70512083404b817d030640f443a90068b3f0c5487280030ad2442a215c05503e213ba18ac6290c56024405941f180721c24362832700a604ec3759131087210948c5407592ba14344c5405580721c4c02a860d00ea0ac202ad15116ca00e4382867d0855010602a83c08073010401c8933109500e60f883150e1e0f2446480410db600e417a8209040e09848a98b0527ae0cc48a1861486a300ac58240398072010435481f1062a1c3c2cf4315a12e13ba01cc1f100720ef402041f186a2010418a81f107921f8e46486db1ced1aa631c85b7861a23420f8cfeb03e10c561a880410c7a167c020863d06a20c548a54351808213bc30185f7176d07c62fe914b0d8a234201cc5b700821e341bc8e75064e2f140f883510d8a1aa438484ef079222a44bd897712c6257c00380388d5316dc19386cb0d5201022dbc04100a604ec01585b706c211643f145b7808232b43c6832511a213ac12a85b6910341248188fcd0b223dda1decf2107791aae22d86ab0e364d7c04d477180a6442436983670abe08623a8c90511f623b446988a7115623f2354c3790d523952343c6cb1c0519567798398808301044bb850d146110ae8a99321061a0cd40f582190be637520e2c771078101ce3ce8ae68083071437f800709de0f240208073046e0dc418f824f04ba07dc1008881050a2d9a039c84b0083071437f83c909de001c1b8831f0caa1a1c11b811b00e6015c10481f704020eec1e0888100660a1409d8175211e2d9c2159007207a2e0c0208fe080e71bfc1e484ef1f1642a401f8c190ea201ca60cd01f07d51a1e1b18687038a1bfc1e484ef11922fac34382130caa071437f84ef079223240039153061a04ec01981151d963062343c655038a1bfc27783c90d0e232460f82cb11920fac80f84430de61dca60fc05707760f0457387708f9b0b2c36d87cd00ae0eec1e080350ef208623e6c3eb0f9a407a010c033004204ea343d321160a00cc1e08b05006619540e286ff079213bc003868718331a241f190b907d61e22343c5890dfe0f24277800716ca406c46486db22a60c34582873d022a09b485883eb034633bc3434655838a2dbc1048654982f033406e81d69827118c78b89b697e323242c08e5497d7161472a4be99f863f2c3098fce975f1c6c132864497532fac32783ed17c92dbe37f86050236183a15dc0e1057644aa5b5c7571e3507160e287c296cb0c345aa49d59f16039c7f0448784320bfc01a81e9019e4bfc89586f3090d2376104884584a21cf430247c3973628d239ec30d06c21cf23b4c30d0e7b1bec4ea4655838a183c2c086548d9f00f488581ec8cab13bc2cfc3c911b90ac636d8bae849713bc1e488c8838b071442582b1212d09061258beb04820c4a125c24b047e1cf4839861320d516760b183f78a9e0de21c2c769070a19546a642b1838a1b6c3e186ed0be60ac41bc859f041a0fdc2ce85a722a6480409d91630225167e3768ab687ef1f0c15891530dda0fdc1bc832524020cd21fbc6db0b4200248a9811316090ac60e287c305621bb42f98ab70b4e1bb414f8c7b06232d5419a42b18be61bb415c808305620bfc46880cf0d9e0c4442283f685630a7c1588c7b064d0ac6106829f0dda17cc04186db02760ac44a3859f0136044a158d2470d8e3952041c2b906ee2f1436d85a1065e454c582932306c200ac083811102260a4c17780e301061e8c49d87e10f6230643d78433056203a48e54b5f9ff63d723acc2cb16d62dbc5af875916c91f0e0e28bb68f13357c5d443139eae3d6a0e2c313212d03b61a287c30f8a1e243a780e701da3efc1f98fb881db03b40e24313862645421bfcf7b1efe3d3c1bf81aa90833d847bc86131ee50c4e60988a322a6210460991530e0a228c10491af26420c4a32fc65f068a1efc8e88be917e203a40e2431384021b6c054813b062604548a1825b08961b4a609c4eb22a12fe63658e6897e33cdc5888f3897d73e147b386131f192fa67a48b111e992f9e7788f8082c704140b14be5a16642b43099080911722f444580a897c7124c4b6c3ad12d9134e52f84d314892f762318f1717b3187c24a8497075a04bc06d4bd58c7e456a5e7c0e1019e445c7e040bf8db6) (q (ReplayFast.packedGroup 6 0x232472a863b07d6313a05fc0391cf61cfc12a87e2816b1b2423b805705660efa04bcaad07d500ee4cb899923a6267201ccb6b0db600ec0868097017e00ec10480390dd6170201cc0bf016a00e404b81f70712077c1308057007620e401987130db60c34198885c8713015c04883891071077e05f82e3049a07dc104809700ae00ec01c915306c61cf41ab812f1dde167c31a85c1016618bc223868e812f02d405f803b0e2600e436d8207012e09848a9830d082604bc04881de88270984209808b018e035426984668827454c097830d0e261b6c0efc61f0166077a04bc03b012e00e405f81f7040e024441c841305e60b8c54b4097817e09340fb8207007600e48a983630e7a04bc1ab8eef11c60c3419a835d0d823d7c04b83991071134e31a8430877b28445068a0b0e82285205ac0b511ba02fa04bc947012d02d601c80b5007502fe01d86db021a02fa153c3bd0f190a2e335841484871c2438786c509260c9a110ca0902c713f450340bf807600e405f867d02c64a9c1d88b1c82c71bac63540bf807200ec05a81630e26109412193230e7a02fc375859d044102fe27880be848719f401d4163861a1c4c307860d04863b2a05ac30d22a61c4c36d91510de2123c369910908721574568403b816a00e40b1803b22a604bc145845b054e31ac2e08499995a228c243c1cb07ef0d7c1acc45901c50a9e785858307621e7401187c6851700e48a9812f061a02d414582091e164b2435f874512410a2e05a81630076454c22d8039025e0c3499086db051612548a886c30d921b344658357156e078c128861f0d9e0d643a8428b816a058c145854f19590a2e0b180b500761b6c99186ab07ed02d605a803922a604bc14585830b0a0ec43e38e5500461e72145c039016a00ec145915102ea0a9c19280050f3a39542148644864b08bc39e42a7807200ec05a828b22a205d4635871d0f3a10a472a40b58072058c01d80b504431254361914b08ee1b343648e1b064a04bc09b86db06c6232c11081e306c21ed4367910b0a860a9c2a890871e1a05d410c93d706b223fc483890d0b36240a1acc3eb10e2226a1a2c281050a03340708358828329ec2ef8a6881db156c76587170b0d02d601d8363016a00e40b184e70996386c0c18325025e15141b886db063e153c2a4837906ae0b24082914d05720d840a087d510c20bfc0aa82370412093419a873d01361b7480f8005175e03b4483890b121a36a448240ed81da1c0c42187070d3a2ea44aa40b582c600ec05a42b5948a294c28f8a7e83072f145944175908a183a05ac54f016a0de20b1c03902c6060c278816511920acc0ba8cad050f445c5a2417582c600e40c184f102ca2324159803b02ea3c2c6354175850e058c01c818309e20594464803b02ea02fc09b92c904de086445281e912b64bfa143c18309e2059446481631e16058c01c818309e2059446482b3007622948e181830c1600ec01c84f10569060e0b1927b212e058c01d85fd2316451c3568379222e069c5a2874522c64ab20b1c03903062f740c18039050e0594464816300760dc418f860d017e015c1a285d108c50d163068165071e44ec1378f8b20e208fc5b340bf82ea02fc09b832503fe163489986c30f6a341415dc0d302110a1e8a88183830613c401d8bb08307058c5db84f082c7058c0c193d702c6094439e4183849a1cf20b2c183050d058e0b18164856b05d409b826f0e79058e1a282b5007600e421583f102c6015c15d81ff07030ec441c42bb8c1e086413780350576121a0b1c03900762f141a282b502ea04dc1c081628857031c06982fe8703125436186cd08ee48e431f860f04de4bfa1a2c03b09e246bc7ec86ed0be62ada124c99103e313f44c7403b80720804107803b03e2092431e878d22b60ef435f91b50c15092601c81f10076083c10083710db60c7c3048249071e1e7438d829b053e1d141238381068a0fdc5b3434592f2266a145c49322a507c60f883450f1907c601d820d03f6083c01c82010c120a2c05f81f108c50fe616582870d120eae85c83858f122ac2145d09709e102fe387838f017d07c61d68f17107102fe05f8183183102fe1658287070a14e485a403b807200ec05f9291041a07ec048883900660e243da849509ce083c1008b510e3a1e740b340bf807600e40fd820d012220e41c480bf05e207c205fc03903f60834048883907121ed424a80bf06f21c5c0d4828a83e307ec10680910f6a126c17781fb012223e49958462807707ec36d803b03e218f43c683452082074c5a7845b163d0d160d4810303ad07c601d820d03f6083c01c81f1068a1c5c32185c126761ed40b343818eb22da21a2c1fb00721b6c38d83790d961ee4193808b07020eb447c42c1875a3c5c47c41f1807608340fd820f0072080436d81f10e2e190c1bc81a90516386c097832507ee3a3c24a89570c1e1b0c23b87b50d9e442c06985bb05630d8c346428b841a07ec36d81d7018e0fc443e87b5064a125436986ed09e107c601d80390db607c438d83790d92153c24a41f1807608340fd8039017e07c4045884683e3083c10082b50c1e1c743ce8175064a04bc10681fb0db60a9404787b515c902fe01c84f106f21bb460b911703521cc415287b9017e2d3a01dc20f04020bc414f803b1fb21c743ce8e5483070c7426941759c2e) (ReplayFast.packedGroup 6 0x17e01c806309ca020c365832700be0804107818905e21e348cf81d308b6053202fc0830d960c9c02987130e2a018c01c84e50336060c10f87a308961f84136820903fe033c21581eb00be449c15b809a80bf47243c093470d7e1b242a2881300be077441f405f80be1c4438983710f620664074817d270a070c49d8785087a1df2136c26d0311020e031803922a64c84041837905ce0ae478586db06921bf41868381160a2d54468803308fa0cd441f822f008d0e06270877b1722249a173c6fd061a1b6c5738201041e0b9c5828b5508fa20fc17c816e85cf15c43bd42b980c6020c01c86fd061a4c848a986db05720cd40f182e7041237542ad84850c290b9e01c86fd061a018c04182b9066a078c8a9837926424c8c11782e7160a00cc23e854f16690b9e36d877b025e4bb45c89060857300e41bc81d30dfa0c3499084e50db605445aa832f08ea1dec773910910ba15fc2e082190dd6302c5b7894481070ddc03180390db60d8404186fd061a4c848a986db160a18545aa802b066a09345c1855b109216dc297883681071dec04184290e3507ae1c0877a8107138415c40638072018c35f86cb064e0b9c0f7870903d62d5419a82511baa169c2f9808300110b9e031838303360bc43c6919f01ea0d840eb419b8d960c9c0c1844b0e2a1b2c389821f0fc20c9c0c187a3268e44d43d8817d03360b9c2c1879d000e2c3c54e8269155d0b9e36387170d5a161a0cdc19b06c20b9c9918bc901350e0e03183830312083c5e78b6c8707018c365832700a60824100888b089609b63638713049a026c12d91270f3a30bc002419b8d960c9c029820111160bd422541898c1e0e22031c0630072045e0f78ad880c709b401c91532642018c100820f022e3c8415382b30312182a08bc06303f6080401c86fd061a4c848a986db022e3c5c0cb818916aa05ba0c4c6fd05f20fe20c3c71f0311045e031820f04021c7430781fb04da190c01c830d2642454c36d8ee7025e0b043bc883508260fc41c1868924b210c45e2844d1baa091c4d88ba915f5018e01c86fd061a4c848a9826d0db6061c08b820900c60acc27981dd00f6066c19a802f07de09441dec04703bd045e37e830d0db6045c1a2c6db08ea04bc884877111ce0862031c187007209b436d8209068a018c5278b04868b061c1048605000a07dc1b18039061a4c848a9826d1dce04bc20992590ada0eb41c9834515f61a245d483bc88273c5c059418784da1d7418693210072104c78b818688270c3499080390db6104c13782190c1e4a0c4a883c688270c3401c8b7100562c1405a8412830f1b6c0c343d7819e18921c1c03908863a443ae86db026e04bc4db838307c241840fd8bce87070eb445283d707060284038444387b60fc43fe84848827046c57f426d84da118a1f7c8a70a0623f217cc30d0db618545aa85b084db00e436d826d0dde07bc8a3926b061a2c145aa847d02dd09b601c86db04da0bd417882f922a64c8418686fd07de045e2798b5511a2045c30a43f98db613cc48043ef8dfa0c3436d8475025e1dc406a846487d71be443585c48717140c4c7426d850e0de20cdc6fd066a078c3598197007a09b402341998332066c3d081ad0f5d0e2638e879c867f1d6c63f88c8857315440828c0d088a119a12aca67074a28ca121c4932279033e07080cf05fd077e1f58ef107de2f9a0e2cb030a06382a0d7cb53088e207a0c4c7130ac605d20c3c1ff0ab605d205fcbad1e760fb47d68001017e05f47f24175a2ce22ec01b40bf9fde0fb47f840b58e26158c242403b8076266a01ccb6b007202fc05a817509d6148c15c8f5106c209920bac8ad17c639ea05ac039017e02d40ba8189030e0824107859c8313148c0e889411a49061e01c818702ea148c7a880bf016a1b6c0958131061a425c182825b031221ac30441898a46139c382825b0a4607440c881af17b60d2c369829f114a11fa0c3c1df017f454405a80390486095439f80bf075e3c5c40d40bf8072090c12a83890e7e05944648057017e02d41e0802f00660e2c0b38363000a061c88f8c392169061e05f80390e7e05948a980b50486015c12a8389078200cc017838b1192059c0028371063e061c80d8237067e1efc3e291d10e9e2c444ea81892079061e1218057007209541c483c1070e1cfc0b280bf016a05e438e81c50f9a0a2405381870a9a455461c8c66871322b409a896c84ab00e412182550d5e0f244648bea84ab0eec2e0844f026a22d424b40bf8486160c05f4243807202d4121825522a604ac39f8c12864b156c2c64255807218041e48bf1048700e439f80bf0072090c30083c91192395431a80b504aa2db422183eb064a00141fc4255817e00e412186010792232472a863515ce02d438e88a5012e0fe4991873c848700e405a817503a24f042228f7508cd05d605a8462817f05d405ac0b503be1e1c05f8039016a077c8a38255115a04d41218be3064e180c3438c6a83bf00e44c084ee816b02fc01c80b50e1e452c2fe86bf0d8a4ab41938135077502d605f8039159a077c09a80b5092d077e01c8acd017e0f241dd88c90eb902fe05f803903be451c73d825589d639cc5db41df807213bc27888ad026a0744692887d0bde260a05fc039017e1c3c73d83c91192077c80f84430df61dca0efc0bf00721cfc3878e7b0792))) (q (ReplayFast.packedGroup 6 0x1d4c32b41c380de132c18680170db61c4c11f8e7f1cea07dc103836906a2070c0cb8569166a02ca1a8c6ff129e12a40e08bf30cae0fc4342423f8e2601bc003830d002e1b6c1a8837503ee081c0e18569047e066c21d423f8db6005c003806f06a20dd4186871303ee081c0e185690d9a132c56c8533234e08fc31a844d0b5e0fbe08a8b3486eb1bfc4a781c117e6195c3428f710c9a11b21a8c713061a1b6c1ba879706a2133421d435186a201bc0fb82070dee132c18686db0d2a036c3668151098a14c456c437580de246c27f8501099a285a0a7c4cb049e09445f382ca80df0c34037814f04c71bec117811b0e26158c682414f80de2604003830d002e0dd40a787151cfe39d40fb8207025e057c96f80b30626098c77383d10e0620f43d3893f11ea42ec54a414f80de07dc00b8375040e0fbc0038981029e161437086df14e50fbe4c08007061a1c4c8a9812f07de3b9c35d80b287df0fbc18988f487df0f44381883b2182210c383883d21960fbc269893487df0534755855307de23e4203893f217a2a52269ca631ee2299a1bac3690dee1c440378981000e0c3400b86db06ea07dc10384d30f6a1b4c2a9814f029a24b457d8aab19e212d43a98a5089a7001c017856d1dce22bc1f78555029912be0ae903486eb01bc4c0800706ea22bc91683ef9162140c49c4375840e01bc18686db023a04bc193414f9496140c4b9414d8ae6202442185430e05047637b871101661b4c682822b0f6901be18680170db6454c08e822f2506046c0d989bb0e26158c0378b7126e2035425786ba823b0c340f581f722a604c409580170db60fbc73f893106d2001c0a683750239053638a800701661a541e88703107a210c38384d3029a145c0a785510b264472269d0cb1d560f7c06b43ef802e15c40f580070a92066c072811d95ae404426983ef09fe04720cdc1f722a604c409586351f06066c203893089a720ec86088430e0e336c2698dbc8b0b1c0c41e90cb029115c600380170a9213342b5c00701ca1a8c0a785510ad640cc531456b907a1e9c0a682cf051a29922a8cbed09fe300a072c54f0dc2129407284ff145d153e3818fb5107a432c7558e0f09fe370a2a4c0d7245a145a06bd2bd09fe035a2a1c6e10dc628fa269c12726ae2fbc7b88bf688bf117c4d24413802e3c6420944cd8db61e7a263c9ab0a06257a189c635062512d64d6850912bd121627e8a52850311d406488f91cb1057e637815f01ba0a04475446d88da4d5a232ca7714f6192c53f404180420102227c4b524050a56265829502c911362b5819a888704dc4234315a49210c20cdc0b30336023c18a443d807a442c9b9443b921e2baa21bcdd109fe3872219c47b251d10ae2aa85991d5215ca15cc1270a0a19748fb82b915ed049e09391f523f510a640a8f7088272bac206c569080f051c0c1419b8d1202cc310861d01a6066a1fdc6230509049e6e98dc91b9d02ee05d812687f341641b990a087e30b3c95a43a187e236fc1d083a51b210fc61d183a51ae50fbe0038bd6879b1b347af87b482830f340a041a9835215421efc7130ee90f362f485e314cd0eae4bd83898a06294a1c1cb7911050dfe0f792c2868313ac27986ef24d50c4e389915a860318c41fd862681970374065830086173d747588e3e85cf1bd433f91648573193471242b78ebe24944a584cd125d09f6777859e84db09f402a425995a6140c6c1423f8bba0f7c2f28741155107ae3cc896a83bb136c43b41c39ebe1a520d5c7130d12010c12d82590f39066e2b4831522161a3a0ccc279216d060e2088738829b36f427f8e0882933ed47558a6c817702ec70a85151be1049e05d8e28819f10341cc4063831e052421d85151bed017e9c789ac802f2dac00b4039807a131a00bc0390db6017c990801703a23d44291836106be018c38b834b04ca0c12031c35f06c2148c7a8915302560c3436d871b0d72303414f814d15d62cac2b48bae802f00e402f898122a6005c074909700c61ab401c805f1302005c074909722a6018c12d87132642060c10785f3019e1d1404d836106be2f6c1bb812702c1060e12d8183053a44d459941838e26033c452826f1e2a026a031c44b03160de200bc05f1302005c3ae8d68802f00e437e805f13020c3499086db002e083c03d80630122482c6b44063a6420c3401c86fd00be260436d8017041e01ec0fd820122a604ac1b180830d2a4dc401e85690c12425c0c1401780be454c0958039002e3c5c35c40179e2e4c8418680390dfa017c4c086db00f60d8c8a9812b002e1dc4137913b06be1b3419a8ce70976454463f80630e3a41c46178f8b2152060c11f81b7030b18d402a4017a6420c3401c86fd00be260436d807b06c6454c095849f06e20c7c11b8aeb16e20dec595803d1f7a15a45ae821f0d12060c37f8e81212e096c128835f06f20cd43cd81cd030a1c6c18584b10c8a10cc20f8017070a066c1a087bf0f8a3c4c8c6874f079a066421b8fd6833735446ac8d610e82358a00bc689046e0dc418f83410f821efc3e28a911e2646343a7801703560c4c420819b033106ae0738be907da3f4c7e881ab1f5d066e690837e83330c4c58b8f68802f101c00b41838d1231fc2798063000a077c1d5414d8db6148c606918281d313cc19f408383f6083457140638db6183c30288bb15d5) (q (ReplayFast.packedGroup 6 0x203486087ad1ee242ec612412584f208fc0ae8cb3024a1d041348e3e82bb32a45e3815d0b923f6c9ab40cb8402032c05987610152013400b814b8412052a11fcca31c6a304411f8e368297052c603843709fe384c64f8c091c3208fe167800c8297324c6e3823f19c1032e26680b2815302cc5bb80138152032c02680b308b6004a054c0cb0296005c1d0915306161aec09b80a9049a08b40fb86fd016618ec18682010db60a0447c8be308ae344c218869100863ef2054c1f70dfa02cc31d830d0402005c36d83351a6a1aec0a980a905022f8c02c8457089e10c21d0d15303ee032c059845b009a13c444d83e88617052c10080b3002e0c2c8a940cba2a608240a5804d074209e4344801704020014302858b1df2032c116824d179a0fe21d0c14b009a454c3e180b30402005c185c12f026e07dc131414b82961d84059414b82961b6c3bc80b2847f2fd46df8dd11b9a0b3c2e4872282bb32a46518eb11961052e0a5804d0f85052e02683a1009a2bfc0268209061a0dac37b87110166005c36d836d238e0b2c002860502960ea40ae83b10f3e0c2c8658829047e2eba1d8cb131962387433184ae82bb2ae46848ced190a057467c43a999462c0c71a8e0b1bd605760ae83cb20690e864968afe82db15a40b641698c623952059c30d0166454c0b4898102560b9c2728d68872734d48794169816626040b443419c9e1a2a173c6f1068103961e5842a816702cc10091530162082407282e70dfa1b6c1888b05049e09342258a4e86230c3418840e585ce07bc1738017061a013436d820901ca4b0a173c2e706020b9c378915306ff0c340978341a60237ba12cc3a1075102ce059825906031bc41868b5526020cd212cc0b304b10a2e99f836e823b0a2c18040b3823a454c09b8017025e1aec0598713061a1b6c0fb83cd0da61bc4173c04d1285032e13080cb02e50476173804d24e6060408e82e7009a49cc49692c285cf0b9c56282e7023a01341bf42e7823a24b429882e7103e12dc1a042e7823a24b436d830d0f2e0b9c29883e10683478c5824259809a060208ec11d04b249cc2314259809a04746c6420789fa27c208ec11d0db6082410390e1061a0e4a103c04d1a3e01344478942823b0c34193811d0dee05a4870836d004e094419a411d864e013436d812f026e047410390ef09ce2442103c915116d070e12c850f0a022bd20b4c04d1a3d046e94e8dbe81d32a742818c0881b71054316404d8402082402640c5876223e2037cb9122010136037804d0bf2046c37d822f0ccd0306381883d219615e47da8eab1b2501360608007061a01bc00b80c502d2013406d802d005e03442b680591dcd036e4c086fd0c760c3436d9153026e04bc77c8d1301b60eb42188fbd0f3a1ab4225404d80de031422d8bb302d201bc062863b000e1bfc02683411caa03a412e8f2a809b05a403780c50c7603041a09153004201041f79239009a04ea0d4c01b035105a603780c502d2116c18e416980de031422d806f018a05a437f823709e2081c5ec808d003600ac04580c701a243cc0aa81c287d304dc3c788f8840f18ec91f416980de031437f816908b6352a0b4c06f018a116c0608169000e286c1e8858482d303143b0806e81cb1bf43bb805907010316062898112cd031606080c501ca05a400384a701ae3aac40190c1102e311c3c892eb159613d451440e5800e039428b40c580de1c440628d691caa1a7c5a940bf817e216a062c6f70e22081c0fb80c1061a1bfc36d83e9018a454c0958375078610f412782cb09de077a1f4c0c1061a1b6c1c9c25106e9031616587c90182001c06243758dee1c4413991431195031656283750dc61b8406284ff1b350dd62a7851086a3077c16542638d76053a0eec1010c51070e29c8b2c835300bc1e08834829f02cc203803681831e2c037c30d0182098c18680070182053c0ee806f03ee06a40e1802f0ada06ac77341c3a2a607dc09786fd000e0c3436d81c3035621720e1c475038506a637f806f099603040a781dd22a604bc09b801713020c343898ee7089a02cc31a8daf0352144c7b78fe683bb01bc438820703ee01bc06084cb0f6a454c47c80c912d1070e2658494829f030403784cb061a1b6c38886f7029e24b40fb820703ba0a040e18a4f10ba2d8a0eec92d1b5d053e18686f70e22030403780070db607740fb8207029e1b4c43887b4829f1bdc8a1856d071a0e4c0a78dee847f42f434b88d70c9223520eec0c1130207dc103891f03870c3436d811d006620e2060c30d002e1b6c06086fb045e4a0c08d87130ac61b4c1fe88cb26e212ec2e286790d76036a060c06f000e0c3437f80170db6070c0ee868906ea1bf406087151cfe39d452780db040e233c8968b911f7a00f43028c470c9e2f941f48a0b02d608fa060c06f02d201bc060893d1421030600b800700de070c0ee81eb06a20dd48a9812b03ee04c434484cb0dfe1d0444680c113ee065c29986051346311c8b582cf0c962d7c81f872309f232621a8ca7313fe3aac8658a79136a29f4414865882d305a4505423f894e261c3a080d6835306a40ea41dd86d2081c0e1806f002e0d4411f83f101aa077440f888287e31bfc037830d03ee1bdc38884cb0db62bac34a803d243614c463f43518dee1c440e186db119e454a11fc6ff0cda2cbc25481c117e6) (ReplayFast.packedGroup 6 0x462c0b486451b3211fc66e819f05cd021600681bf00721b6c88c86f7061a1c4410989190ab6190425085d70e4e07fc0ae8085117e031c23340858c821c4476581bf06d6337411f87db270d00361b487110db60214864800c835f37b4905400d835e454c01c812b00260d8c1b6916b001a03cc9988190801b082401c91530262004c13781af010a1d841b181ed026a181c0068bb30ad506be8a98039026204ac10480850ec207b4186871100262b9c0d7826f04e508262eb8085a2a600e409a808503da35a4009836b02120c3438886db21223c2c8c5815d026208641ba802d08a9021601c9153026a02146b440bda2d64c5a042c08503da00e437b830d0e22004c36d91190c8a07ec5c980bd025606bc6ea8272817b1c440c98cdd0066047c0344085807202f48a9812b041207fc10786f7061a1c4400986db0d721dc41398085047502f60ff820f0e2200e437b8919061a084c36d911906da15f4369872702ba02f411dc027047507b61b4878b0db60f7c01c846302df1bdc186871100261b6c88c879f0c6e18cc8c5815d0262086413782e7005a0cd46f784ad0bb505a6009918b026a057606c8cdd02b9046e08d867682b72e4403440b19d960b9a01cc36906c600e43b18168807302c436d830d02de056c1188169041a05848dc91530dee1c440f6861516aa1b3401c8ad883db08c411986db061a22e4009892d11f207b4131c64308c505a60b7815b0162454c0b4824d80264b8a0b4c6f7061a1c4436d855b1246084c30a41618c6e061a0adc0130e8a02c60b786f7061a1c448a9824d08420cd41b1815116aa3b9c23a892d056605a40b0876303b207a402980130db61dc410c80b1018e008c17d857f0af63a1412381bd02b6231a126c16f0dee0c34388824d066a2d5449682dd08c509368a9816f0dee0c3438880130db6014c19a815116aa11d449683450ee2082606380d508d1077e425835083ab09a40d840bd84261bdc186871100261b6c298860d017a109440f80d5096e478c35c416f86d2454c37b830d0e22004c36d81d500a6077c09d861516aa00ac08a8325066a0b9c0b785a10f49077e029836b0dee0c3438880130db604bc6f7810903c60db481c8401221614ec2508763043105a6388816883ab07540f5409789da025a0eac6db03aa1de40ef41ed8116031c55e41df8db61c44186915303be10040ea813703f620e4439850f10b5077e8a981d5041e04bc37b830d0e22004c36d826303da09cc0b7810901ba009a0ead153026e1bdc186871100261b6c13d81d503be082412682bb0d9a23da15dc30d0db6125466c82c0849b1b6c388830d22a608240ea827b0dee0934366849116c608c4465424d841207548a98137025e0c3436d8911040108260ef827b22a604dc37b871105ce07b6009847709222f8410441df84f6454c097830d0e221b6c0f681df08020c043e3887310c6224c42d887f115621a20f6d3bb11ce2d5a0efd153025e1bdc186871100261b6c0ef86d308ee1f1c15d88ca83bf0b0c8a941d584f6004c1b19153026e1bdc18687110db60db40ea853517c209340f682cb0c1e077c33a82e6849b1b6c388830d22a609342008137025e3b2c33a8301060a2b7431f9238860b454c09786db0e220c3412684010f8e21cc280887e849b454c37b86db0e220db4186812f02aa004c12686cd0e8a232a180d2a70f8d093637b830d0e22004c12642e780261b6c73542c38026163213dc6db0e220c348a9848f002604dc1318cd91d960862131d153002604bc1b68155091e1bdc1868711049b1b6c0b7423f805600bc23f423b8d9a0c3400986db11960b0c11a40978596183c04b42098c1a0ef416542018e2222120fbc56327a5046e3538d110d4e046a0d9c01304f506c644e8f5c82db334c686840319f1003617e8247001901a6884806882bf1a0433f80e2809f013c182415d809e368a0a5cf8b182a3f82092cb7f0a0a2e6208dc2cd17a5045e19e8cf0809b01344c640e1841a07ec41c40cb96f6143c54740b3932213544c6409989fa2a22026c4d1131500365dd8bb9176a2c9c5a18677001900e63798b530a620262009c013235e00e4026889b00260c3436d8017045e4a0c0a98059160102a609b88988073004c186822f250606cc3b44013802e1b6c009803909ca02a478c8aeb01661c541878433040205b2059c013212e004c01c86ef002e139418680b324d6094419a81531a6a0dbc070846a8167004c05480b3007213941008413061a1bbc93590e121de0dac128833509620e4493a40a9802600e427281168073004c01c830d22a604ac1734039a2a6032c05480390025032e00986f106fd02a6009915109ce0c0201cc6f109d60c44128870e8027004c10482010166013436d8039130208ec0b5811a8073004c0fb915304020c3c0af804d01660c4c3e140138166005c36d801301520494065830d22a61bf409881f70296057478c8931032e13cc1c9833f0d2a00f401c921b08ae066e0a9853e82bb116c059414b802e0134054815d0402052a0aec0130196080405480b30f16066a092c0a90166004c0268017019608048a98209026204ac0fb8263024a116c007412584f204947258cb1184238e472384270e8504960928bd31a0634546848c851a1a3ac413483c50361049613c823f024a05747228e3f084e473a0aeceb11006))))) (q (q (q (ReplayFast.packedGroup 6 0x73c24882d78fde210a0e7c36d04c9072611786fb002603e437f934b014e2d2c95b81c9039e1b7c16b8c6106d2113a1aec0130dfe4d2c18280270c86001c91f8c61202220f41ae85f924522b821aec0130dfe4d2c1828007004e190c91f8c612022210c383856f0c0a199437d822f13d20d140fb86470d2d062e077802700261bfc2b784f103160ba47f981f50406023c2348257881e05ba0c5c31d004e097437f84f11192004c19f82dd00c3141407c402781de009c5ac802700261bfc48980610a1603e2030c0130dfe4d2c1d18305000e062c2fc88b315c20184630418b80261bfc9a583a3060a03bc003856f0c0a199437d822f00a2318436f825700520d14323863703ed014600986ff07aa0db41b481bf06d61f9a013cd69094e0ba437f84f101de15bc01383570f1a014418d818b233d009e07784a706c20d8c37f84f1063a001c2b786050df608bc1ab80510266009c927835d264a0e6c1df83870b8a191c5eb84a9107a432c2bc44a98e061b8c52344a78dfe004c4898507067d0bae0fa825b169e3fca077c56f05d603bc32184a703520d7c1b0826515b1129e32182e90db21c6c39b8042894310dc2788f1701921bec115822f04061ed43fb849725060d8401343598df61c4c2b189e51a0a1b442c7428786be2a6a077c2eb06c6001c128825d050e1624077919485af18dc687867b03ed03be009820303ea0ba41b88237051215bc077835b0556132c43882c58f6a0b12155ca851f6a2b3a077c6ff063a13c461c853920de42747c482ab01de3c9416b428785d61bfc2b786051e421e341af8361050e228c1ac42eb8026001c37f934b07aa0c1425086fb0bf208bc11586650616190c25382eb18c21244421883b0e0e43044f48407868a1b7c37d8f8703ed0bae3218369037e0db41b58407169e0bac76380e2894f004c21844a18026053657085550dfe4d2c1828007029912466cf8c5e886333c419c8aa485330eb488e84110ca9060e0c183ad08220a64218409d892202742838e708923129c5a39217157511fe2828cde877313ec19c83b8867f0cfc4f9422b80620c5c1158dee8223029c7578111032111de0fa820311b614b2236c635106a482c2088082881f029c2078b4a88d303243ff4457987233ba22ad37b18a90a3e134828e889f46447f9411182222d22207c1cd038e0ba47f9827701c6103c905882f223a477a109c03506cd04a635f8128806b00d4918409d8dfe0272104c213041111369e79032888b08e42cd40999516142404c443d887a13f42818afc887b37fc2848af2861f39d40d9830f249910ee7558519100510de2fc82a687031c4c18686fd0db60e02219c9eb067a2622215c65b20651086182934a82bf0db437b815f0e5e14d44ed44138b7a2592204c985067a1ca2203c6f70cf208bc0fb44038ac6216215fcc4b06762dd20eec8011d55037631880dd057e07721fcc55525e10fc68658c0487df13844d343e18cf22d4a1e6d0c123fd0f1655f8974858b125c2c782c509290f0e009884a877b00cc43741838ad2060a064c477019101f68e4807c87631a8442b43a9876617621d0c73b0c1d0e4e389872a844b04b411243918db2168a1bfc2e7195d0dd636a872485430a841ba819086fb213491a4375832a044466e435b8db211ba1a8c64d0d2d0d1691389ca867f0ce44e243258a16244a188c6fd02a211f49b7430b8dfe416c2878912860b135c2b3833913810c0654f92c085f732e419c932885870b0c19e88c08587237c19d88c285834ca419d80b285771b342b0849a856f1b34363840884ff476c4e5427b803a04cc06c423f86ae08ee1048361042733742e592348413074480741ed99de1c020aac1551525077e0ba80370da20f6c26441a39b1236148f08aa283273d8c20c847509c2030c59a813882df0d5c5a740d7930e129c90b80d682d340448198a7282ab0cec58641478a3a136c9e38928826b4f0c26e93c8811302244cc411fa66e271205ec2e90085025e3349260810b1b7c74e406f8df209fa036c6ff001a004c1ad89fe80731c4c1be400d86d201b401c80970072021400686f70e2201bc8a980b182560c3436d81fb00ce21741ca920a80df00e40428761001a1bdc186871100261b6c03788b90162454c0988067040208c435c83350c1e2542037c06d007202143b0800d0b121bdc186871100261b6c05e812b026a04c40dc84ed1a960804037855921fe053c1ca803d028e0864139863f049e10c42a6809f02aa43ac4a98f6520f241fc809908d07da068a05ec363007201b4009811f23160db405e411f807201b404283630ec2003418687110db63b2c0b4811f218a064c8298b2082d3153405e408580da00e4042809786c63c62042c039001a021404b86db061a22e4041409780da003404b903906da111429d4097810a01b401c801302d2006c01780c7115a083c15b88f11d0a025a0b4c08500da00e437b830d0e22004c36d820f03f605a427691530786019c307816e833f264c19e89f482df1b6c388803d0026077a0b4c981007102c600686f7061a1c4400e847d0161021601c808500da35a2042c013026a24648c5815c80db0da404280390db6446400681bf06d60db43f380c700d90216042800d037e0dac1b68039002605a48c5916b033e450410c802d01c505a636d91190dee1c44009816f114a) (q (ReplayFast.packedGroup 6 0xf440a640ab802a0d8c00582a7013a1b64055401f8016005415381a905d2007c56c41d388fa16b20e4c08f01160a9200fc01f0016005415381a901f71b6432180ab86c60a9c003806983561c6a00fc00b002a0a9c0d4820303ea0d8c2b780ab013a1c5c38c863706f20d840eb80c701f61ed4130833106521b4c034801f071a00620d4c0070ade022441880f5089a132c1608e59028d03d64ca833b139102ae00a800b054e0d8c04e801506f2080c0558c17054a1edc8ad40ab81ea02aa0a6c31d0181036e2b1844901b501867958f290e35005600586ff03ce0f5400a814d00c2005437f81e7000e2b848bc81df0cca06a407c84dd074a10aa0d4c6ff125a1dec630839b00d5018600a86ff07aa079c0058061029b080c07fc22f086a1fdc12e852c80c30cfc03086ff22f22b8419f84df22b220f486586171226190c370855507aa079c00384311f6a07242ba40518a5606a200ac6ff03ce002c003856f029a08bc8bc8305002a03e427783a52152080c8ef8ca10aca30ba00ac00722f20c1437f81e707aa074c02889130c8603fc63086df1f6a00540e4c3450736060c23b40518dfe079c0e4814d03a645e41828051055a1b7c63041d3800e45e418286ff03ce0534117830b0c8603fc63084910dbe20ec7da90c1080d072637f81e70016001c17d81c90df608bc0e984f106ea3cac864846283a71bfc1ea863d07ea199c6308bdf06890726005800703921bfc19f8ae105f640cc41e90cb0aaa45e480e891309e20f540f380c907c642c41e581d3040607d423441d383b24c4c82b41a986de334406f85b8822f045c04c40ff8db21de2051c0a304f5002e07f8017001502ce36f8897193a224a037c52303a20a8472a829d17b60642005c0ff0dfe003435d856f0dfe002c05980ff0352182c12d81fb061a1b6c106816122a600340ac806f15c606e41ed845b0ade0eec9af8b3a80df065c18686db16aa0084941852b0b5616841e7806f06dd056631e81fb22a61b6c771877709c2456c1408159255605cc8cf41a981fe1bfc36d825b0c7a0f0c0d489810397092c38d41a984b602cc005845b030f104c287843282071bec18686db160a2d5408a92830466169c2d585a122c21c540048d35060503fe00586ff03ce02cc12d82c301df1e340e581d307ed02ce07f801701661bf407f830d03f6454c02986ff0db6096c31e800b000e15bc03686df020609c40c38c7f09e60f0c0bf80ef119210cc0d480b082ff3ed42858a3082f71bf41868b5502f5040e37f800d061a15bc4c0812f0826182c1e181030d7602a2081c1d9268e05fc3d840b38dfe096c07f800d020602cc2768d4b22a609c437d80ef078623240588d68820703440698e7f1e420dba059c0ff002e03fc186915300a607ec41c89810db6002c37f80b304e2100427883c3119102ce059833d197103fe12d800b000e1bfc2b782c303ce1e341b1835f06c21c0416f81030a3a142c07f82be82070d841af836305e2001c37f84750c160bac081831b0d8e03fc73c800924810bae32385a51c7a4a2c5eb42df8e020b0422b42bf8a0a0afa161cf21058509c62b786ff0016182a12dc00b0dfe15bc30741c7838e0c42077c30d0db61bec5aa8b05250604542d0824f11921b4a013c02d0036086a005c56f0026009c00580ef0bf22acc0ef88a3090e1e320efc63d00262b8437085550dfe4d2c00381df01f213741d290430e05077e3bb805922b503be005802700261bfc2b78605045e03bc174852306be0d840ef86430406096c0d4826484b71b647b1871b224a458a0efc36106be0ba429188a306c6004c2b783ef0776077c06a846683bf080c11780e30a5e0f748f1886b0a5a0fac59d867b240d03be2b786ff0c0a002c01380130cca03bc00986ff004e002c1ea934b045e07d4101825b03be318436f92b701f213847b1846915de04e412ec1512505077e3218b5306da0da41f088ef169e3b1a077c00700261bfc9a58913074615bc0fa82030af22024865884310521a5c3238b5318c2404428589e9099603e41a289a70c6e1f7c29e400b83be17e401380ef0dfe002c27983bd06c20d7c3c68f210dfa14b423d8ad905ca2094071400b81de077c3c6831b001602f2112d1630e35077e0778363004e1bfc2b78605045e077c63f84f31e2e080c12e88c9044a05440a9852d08f60f6c92b8e3d07d508960fa8605045e0d8c37e9283249e0d8435e827083bf009c077856f0dfe1814117836305d207d410184631e2e077c7f9846905be12cc0a883eb10d60044216822483bf3c5c10181f506c6004c0ef81510a5a04e443242df86c207d436c8605045e0d8c37e9283249e1b2c138c31904e1077e36c8605045e1bf4941924f06c21b2c18c81df0fed09c630282030a5a077e0ef83db1c7a0e82077c01301de0726030833e81df129c00986ff26960cfc26f80ef0bf22b8437081c8839f33448f141c980261bfc1ea8643004e1bf400381f5040609447da8345030600dc0c5c7f71b9503be00986ff094e4d2c19f84df000e03bc63090110626210c882834481df15bc37f860506d21c4401384a700260cfc1ea84750db2080c12d80ef1fe6062c1d6827110b1062e321847703060baa077c6ff0a12416a013c0ef03162d640c5802708b61bfc1ae801326960c141ea818b004e03bc003856f0c0a19940e482c905be) (ReplayFast.packedGroup 6 0x1c808883d103200d436c8c27026a31a40a3c2f5021a0acc4e58f43008504d6005800723a6485c09a4145820a001c22b413593963194092c40d016500f60039011107a1bfc01e8456820b295427e8a6081ff4b9498240fd845e4a0a07dc09906762a92073c10501c6116417f40c1824a13f427f8b8080f70a440a287a90d6243b201ac0c1006a01ec00985470825030601a807b00260cf41c5841280f700d4009898118b60cf44c584ff131d01ce37e84191ec604e418c8151066a08bc0c9403580e61bfc01a854720b501ce19c86ff006a225482d403fa506043c6f74035806a03e401f8d00806b01cc01f80350dfe138420c8f630ef6048c096839b13e201ec280891280f7002c0648611068a05ac4dc89d3061215da039c03f00e6340407c40738dfe108401f89b9000e01cc4f7883d236501ce86586ff03ce001c0308eab0d861b4423c8ae1045e37ba030d0cb04524b142bc403f807e03e419c92a0807f002c19c899f006a001c37f803f1ec624b43bd812d18c20e6c0308345204e270c54c880302d643041ff85a923b213dc8ab40618832138430880c9153100fe37f842106722704371800b133e00d400386ff0e0620f43e58819007e270c0308c6106d216a403983450aae09a430d84f9069901ce22e815e80c30ce40038c5d19dd00fe19c8a98807b432c114857902460e6c87a8e58806b0cfc103833f0672009627e89c2803f4d2495c40158a0e128c6ca400b802a005c37f8015001a1aec00a80130016001c2b78025006a190c01e801f1caa0f4c3ce403d83f6454c029830d00261bf401e8b5502f64a0c1278072807b1b6c5718ef90f3a01ec0d7401f802a00d48a9800b000e0f0c3ce801f0df602c401e401f801600541e18007004a1bfc1e484ef1f16007c01a845b00da0a2401e8179014e052c19e824513f64ad44fb403d804a07aa01ac015002e009400a81fb22a6014c18680130db6002c003806d08661b7c1e1879d006a1a542a985731012210c808866f067a142c4c540358dfe0f2428582ad1405009600a86db0016001c1e1879d2192005400b89810069007e00a8017002a004c00f8643086618dc01e89810181007e00f80150026023c56a831f0845007e00a81fb00261b6c0058007003e00944c0803d1caa0af43ce8b4f279500f600a806d0dbe004c00380e70865009600f801500da1b7c37f915300a60c34005800700c2009409d8b55022a00f463f84f319de144c48b403d83b21bfc6a584ed1f6a0d0c82b4025883e076437f81fb22a6014c18686db000e120441c83e9075a132c7da83431daa41241e184f11eaa127c37e803f007a37b4826905107da0a0c3e9802481cf2ecc0bf40db80260306287841281671c4c201409d83f6060c41c4061802a00d60098186803f236400ac00b000e0054153801f006a022403085230e7e3d44265836306c21c0441b91d3242e09fc07a86370df61122042c27f026a474a030c1eb0016005415380350112001c1ad827f06c63d7438090cb010900d600a801f00160a9c1b88007046e0ba41b188a303ea148c01a86430c6e49a40b78061027a027407588e90dbe32744f0409da0023ff400084530f661cd43a38b171ff2093c0738f4480c3005401a863700160a9c1b1800700c202cc44f4061800e005400f80350c6e190c17485230ade0fbc15584cb040607d41624035802a0ba41bc800b006a1d5c9eb4035803e00541748523000e002c01a813d06c60a9c030868900861c6c74a80ab11d1018600f801505d2148c003800b006a04f41b182a7013a0184055c0eb0e8206d204ec13d000e23a4030ce9508dd00d617483790db21c6c3ce87fb0f71007e00a806105d2007c0a3800b054e0224164800706c61c0416b9010803f00d40058015054e01841748089003e027438b86430c6e09fc48886d9000e0d8c38086df23a63a7426582c12196256472c8475204e31d4099839b20c5027600a806105d248fc380800b054e022416480070dfe0d6c13f85570c9636a4908829507e220a201ac061053e2b640058015054e01841748089003e15bc1b18701013a11d436c82c90df6001c01a8831083a0a4c72c879d09960f1c6d4821b04fe03f406d409d80160054153806105d20224164801f0df6001c16090111b52210c13f87070ac64844323853d128e16ea030c01500160a9c003856f013a01840448f4106c61c04055814702aa3fcc8e987d9006a079413f8079006e09dc02b81a4815701847a0800b003e001c2b780ab08ea1b6437d87d910961e741e382130436015c24d40ab80c200541b1800b0155018600a801f00160a9c13180c127ae01240e480ff000e1bfc6a584ed00c103069eb8e9327ae012415386ff01fe1284231409d95b2007c00a800b054e001c04e808906c61c0436f80c10c6e327413f40c18016005400f809d06c61c0406084750dbe1b6437d80070ade00d44188e591096132c3ce8fb5078e09fc10d844901fa1054815853c8183002c00a801f013a0d8c055c00705821bfc61c853909e242d204ed3d706f20d8495d401f802a002c153809d05d2007a04ec08901ea0d8c3a08700803f007c00a800b0ade07d404e86431fe6072407d8256813b002c00a82a706c60d84003856f013a1b6405587170c6e053437e8475018212549b7832b02b503062658169018220f43588ea6829b))) (q (ReplayFast.packedGroup 6 0x1b9432680e4824b01ac283811f25ba28640928a24823f4b7450f406b94ba141c96e8a2080cb29ec9d28a7080c31c4c37d822f235e158c682831700c2058c270894301920d62030c22f002646bc4e787130df6158c68286d10ade284c0a08061109e019432381f70c6a250a032ca7f148a1b9c15a872080b3016403284e503de4e6c607406580ca016408f806b111e15bc87082cb0bf6171c87784cb06d249ec0098145028e155409a89bf144e28c44eb81431451051e0b58a2e828b15bc4e68a43146629d453789e304aa1ba42388154828711cc18486490dd21f9208fc05900ca438487784eb24f601ac2fd856f0596171c1b4871114a24bdc0a28143023d051651d84fd1471047e08f89f68287192437480e4823f2a8c4ef82dd211226ba032c06b00b21bc40a7914b09ce49ec8d786f10e12171c36a801300c9027e93d901480cb019404f811f028628fc0ca8a268287192c37387410aae283451789c9239a4b6428684711006287c4ba923b0f2a277a08fca4114da051c507409f9422290c5198a75013e29ba032ca79142a29f451b8a7300ca4732059c6f10daa1b3436888ca80cb200c0ad880f14f20194523406b80b201ac05981ef09ca15bc87082cb0bf6171c389927b0daa2d1c00f8d692192201c0af9377219620a485e40b380b215bc03590e1059617ec2e390ef099649ec36a80130166047c0b58135874a1d2427f88030aaa28e44e184710dd2051409a411f874a29bc4e68a430aaa11c437481848167016403590e10bf6004c059811f111e28bc4df888f144e28a423986e921c2171c1b4819d13ad047e02c806b21c243bc27585fb0b8e004c0a1811f138a292451d84730dd20da44ee819d8612120a08fc56f05961c4c27e92e505ba26ac9bb880113e220ac85e40b380b249ec519805924f601ac4478a5080d7016493d80b309ca46bc0f7815f023e2d1c94a806b074a1d9a0afc4a514b102ce02c86f124f6004c0af8709235e171c0594135826a1d22059c6d502d6061c3a080b2832b28140ad83a50e9102ce2aa8481142a274452383a508e21ba43a4850b15e2200c05987952476279a0c3c555090215bc508825514fa273452186e508e206162858a210c6a0b64184904113c505ae27f8a4c82bf0164378927b029e452c38491af09ce171c5018a2f144e28cc0a38a36829f01648d7927b0286294461c93ab0209050e52c80fd89fa2932059c5cd144228640a38a24813f1ba42e690291d524a1a02cc00b0ed605a4005809f016629dc529814300b2004c4968c61001629c4328877b07364d2c2e685b3029d01663bb8f6308ea1bf436c822f01fa17e421a805906cd050e0058013013e05a40598a5314ee24b4630877b07361ddc20c8f6309c229ec0a18a7102d61d24801880309ea0f320a1c00b002629ec325855708ea1b6407e934b02724b64489813300b20f1a059c6d9021a05a404f877b0736004c4968c61001629ec059806b14e102ce005809f02d2106423a84e10db202cc0648942813f027c005814281cb1734072414380261b6452985030a02416c3ca8912813f002c0098a4502d2050c37b836d013e057c0c2836b11e61cb20c2ca7714e21c440bf86d914f6294c280891321924d2c0ce89b282bf057c066836d0026002c529850104ca244a04fc00b06da06fc1b580e30026294c281850120b6244c3ed809f032a064407e8cdc8287002c009816902860614005801314e231845228a7b14a6147c13583cb2695050e009800b028606165298501029f116c48941438016004c0a78a770aae1bec115822f148a31843738a7b0c9606144898a530a3e140c239872120b6213c099883309960c1c0a1418580264b649a5414f8df608ac11786d900261c4c2b18d0507fa1b4452985030a02416c4898bfd0166053c1d68411241505fe2d48c8482d729ec2e48a70826703243ff83b5026612720b4c00b02c7121452f40fd8632043c07e415ba546200a0aac30913b104d609a880a829b209c9ab414b95921d044fe41498bf24f5a0a3c42907f105161908732826b1fc424541258a364eaa01ecc9f051e386201ace3109fa3882005c00b006a00f42b7801b005a086201ec03d006a004c37f83d500e73d4448f403d870600d601a801700e600f401a800b024a039c0f5412580e607ac01a803d001601ee29182e506ae0b8c1b08265041101ce005856f042e00d401e807b09961cfc03989370a0628e426b8a0681cf148c1af836101cd01ee005856f042e00d41ab8125006a00f4005800700f6131c39f84e1135233bc28f89aa80f7001c808883d21961b7c36c836300f601cc4a680611d561b0c36486cd0da2232c1168a81045e05241e2845b0309049601a8357006a0d8c01e8035001626d44be807b800e148c164836100f6024c91a403d806a005c01a8363007a2ecc01e8455007a001c3e79011107a432c11485790912047e51484fd145500f601a8363007a136402fc4fd0a1225ba01ec03d023e00d4265800700be29242808a1d01920c7423a8e590b1e048c096861114b60d5c2ab829713b9017e26f8162807b00f402f89c309fa271202fc33b049100f6005805f006a0d5c01e40ff98ca485c634403d81fe041401e8007202220f440c80350db2051423a8bfd026a13f46148125028e31ca092c00b000e474c90b89cb024a31c209ac47517fa) (q (ReplayFast.packedGroup 6 0x55c0af830d22a601c4402846f025637bc11985a7023e05ac27f850b173e2e8c5ce8b730c9624ec573416b970e2dfc5be8b8517161b9c28f864b2729057e0ad84ff1315055e033805e817b0c3405e915303f6024a0a5cf5d0af20e945074147802e280c0a38a30823f0db41b4811e828f155c5198a370c964b645fd893b15ce332a08fc1bf0fcd045600f86f12296139c060835712d604161b08523009f48d4053804e818326fc19b89ec81331bc48a58017061a139c38486d5160a040c5aa81150e224d4419a40678de2452c27387090daa0d5c1b08523246a0df412f80a7036e0eec3f6405f86ae0d84291923506be4c9a00fc6f10daa0014033805f03f6026400f9097255604348a585f709d62d3c0bd8d690d5a3fca00fc09900be019c002801715b235a400f80c114a21784169869d190620a41cd90cb08da3d7497d40998ade001402f806722a6014c0fd80990daa04bc18686f10f6a00e400b814b130210f46788afb17f6192c0a383910209017e02f8067000a02948a8836306ae132c0af82f10f1a451c701919f050e055c9738d692732047a0afd0970b8e10e40af8a5d0f9e4b6c97d415f800a029421c835722a2138c0af8a5d02d6425c2e3843901b2362496d8d8482d7252457d88a102c71b9c74e90cb1e95057e5c78b31174e2eac5d28b3f0dce155c74e8309106611cc5cc415b931e270c19b89f0820326244de833713d5017e02f84fd02b604044e1415b800a07c202fc06700be0364972409f813e25720aac1fb041a454c18686d50e2243bc87084eb032e1a540aa8e030c11055687086f10daa08042d08dca829f178432681dd1056111434c414b861a1bc484b81ef0bee024a0a3c6f10c12300404940a18142038a08fca5913ba282451d8c390d6a2922084c99d17822742080c337040d039629c88cc81b30d8436a80a70c861d543dc834a817f056c75540bd861a462c05cc7451bdd01c61869153026204ac1378dee80cf01a40388067181e425c2fb80050ade26040f780bd141228ec4b88a5914c21ba4072850f0ca228741898a5a80cf01a400280b90de2452c275830d0de21b542b780bf22a62294425813100ce44ec13781e9066a339c38a871312a61f8205fc56f11a102e605c8068817b425c2fb830d06d6462c084827280e301c405e80bf020227cc5048a5d1456179c16980d8820304045a393830bc20b4c64183a5273d040623f81010a0a32da080c5e1134227b416680d9874a320a05fc0bd000a030205ec0691302136405cc98100bd02664c080988157268419b899e814b26444f983371389027e4b2833712c1024e6ea91e51bdd023e18a846280e3005c034c0050ade085a01ac36106f207341af8034800b002c002889b0de249ec00280d501a60344063808b005e00ac00d802d011a004c2b7806900e2452c8d7906121e6139c09f83c1011e1a2c3c9836f008a0b2c2a5892b017d023e2b7801b005a047a038d27b1e2e0012034d27b0daa001406a80c70056006c009915121e601a47a884e702723cf43d580710ade006c016821c80d300148d7927b01aa034c047868b012601a44884093800a006c01680130ade0872047c363000a49ec8d7808f01220354069868f0c5618d44884069817a1d52030c3191b95016617a8f071cb9012617a86d90df610dc2fc8149023201241bf403d854a07940b740358c62038c080844103e5001602c801300160184002803506c600f48d7927b212e171c1ab801108be2bc455387d101561d0414b85571b861434583403d801600d468f81430f8500d600786d5235e49ec84b85c71ad22b6497d82f706c60ae404f875512a606c2002c059000a4d8400580110282070a00cca8318150046291836106ae0ba4171826500d5001602c836300c2016400291af24f6425c2e3801900222bec450843d0c96027c3aa8357096a07545554011800a00640f786f10456425c2e3915124f646bc36c82f7002200d43218068802311e4246848f002100d6002801903de1bc411580130ade2ff410e4019a4f6118a002c06100b2002c00281468023006405280d8800b2bfc00282e91fe607d40b74005850e2bfc01a814b08ea2ff437e86d90ade00443448279000a1814799837e802311d436c856f045e004401e8133092a0f1c60d913f0086302c7d980b9201500f6117835708ea2ff437e856f029e1b2c172833521e6302c1af8043089605440d68c230fd6171c9038093104200f4290414f88ea2ff437e86d906fd0046117847517fa1b6400982f305c643cc04d83c7002204ca04dc6c70136449c0a7401188ea2ff436c83c70022088c1a3885907b60e640a7d2072481004623a8bfd0dfa21940c58010829713c40c781650a723c9c099822b0df60acc3448198828f002c6c6406180b20d8c030414585ca08fa0a1c52306c20b8c132414186c20d7c132413586b60d5c189806a80c3002c0308058823f10e410e406b85ca08ea030c06124f60f940078a351ce62e6a030c01300c201ac3b590970b8e047c09a84e525ba052a09ac143023e1b5409a81408287280c28592dd140104d609a850b074a170c401880f25ba28641fc8a24826b28dc09a8a26823f28bc285811e828328cc0c38a6e80d746bc3b5406180260184035812503de058a092c4e10e7e064a035c06522a2139c110806b024a298452c8a3b026b) (ReplayFast.packedGroup 6 0x3044c54027804e00cc05284fd02b500ce94b8068803b0074019815108fa0142034c003272e295a032c00324f61e1c260404f8a12027a01cc0ab12fd009e01382a9235e085a013c02724f61e1c10b4027804e00e41eb83788073425c01382170b0616042bd86b722e620141ab86d506c61d1401c8079009e2ffc1af8eed00aa05743c18047202a1fb43f092090fae1e843c088130f56049c1c2874d074e0e740f0810b0b29013e84b8027042e0d8c01c8581100a011636a804180421c6a01cc745212e085c2c086b722a21b5427181a70449009e0018357252e45441b1802714361bc4271822b043a470413d402780064a5c46290970b8e06ac128929722a21bc4271822b0166087498692be804304f43d5901511d203ac325807c803f000c50d400b80062d6a002c3af076e1fda001c00b003e226c0138045003e003436d80050ade000c37d80390042454c0dc8041010611ec1ed9253079e01bc1b78233058e1712020d153037204c4095830d001a1b6c452913b043209bc9418153002e010438a836f1a6a3ba41638e850896239422d80ac8083054c37d836719ce12ec25c84ab058e33dc3fc40218072000c0138045061a007c0068005001615bc027915300ca2d54941824f008200840c487ed08b60962010c20d22a60c345aa8017004214ac43a8b050df61b6c17c81cf06aa0a6c8204065a2a60c34006843f17c2005c0ac8188809f00e40018027008a0c34002856f11a21bec1868f63087e11d420c80b509c22f84452826f214627e456e80ae8073000c37d8027008a0c3400f8005001615bc01c898122a601c401f824f1a3e02c422d81888073000c022830d003e00340058075009e454c01f8233049e019401c871519a20ad446640398016007c51a804515ce00e2032c045009e0c340019153007e093c00f800b004e1b6c002856f01c210040c4845b0385013e022830d000a15bc4688003008a0c34002856f22a600fc09b826e8007009c022801f001a1b6c002800b0ade005c032898122a604c400180690c16013c0a780df21221e7458d808080d3011400f800d0db60014005856f013a28d405f87151a6a3ba422d8e8500d102fe1a480398a16288a001c04500ca454c098812b000a000c00b86fd061a007c00686db001615bc086803914f61754303847b032e02fc04181e305fa2f841234065800a0114001806502f502762ea80dc80cb01940028045004e000c00b801f001a002c2b7809d02b2175406f409d804e0194001877709c2106423a8f63000a011400b86fd003e00342b78171114a0b9c13790a317c234d497989f880cb000c37e8027008a0c34002856f00ca234436d8f63025e11d420c803880cb18dc0bd820d013a0e02001c01f008a003436d8005001615bc03a8065130202f435f8003019617540a783491795032e06f83491a3d019e2858a34800715bc002804500ca02f436086c322a604c40958075003e003436d800b021a29ec2ea8607017e032c31b81fb00ce03cc3bf81b306ca000a079c6370276091c0798c9b10aa24aa09dd12104f9032e36d810d0c0e04c413782fd02ad019603a801f000a15bc09d8065071e007c0058045001a0c3400280cb03f6024c35f874b01bf29ec13c80bf14ee2fec0a38d148197007c0058045001a0c3436d80050ade0374029918b114a2f84137913b1bde1afc1a480cb14ee182c1238eb51cca105c12040dd8c0e046c17e811480cb007c002814b0e2604ec03a8045061a007c00686db000a002c2b7815f0c6e08340fd80930d8221e4032834922b600841878d3501ba3a141b780df082a0a8c3138eef0c8e058c305824682c72ef421d8bb480cb011400f800d001601920afc13b00ea011400f800d0db60014005856f021a29ec0af80bf977a02fc5da415f8db6043417e860700a609bc0abc3c3048d053e2e78a70829715bc1c740a9825e02a208ac6890229051e0a78d088277454c022403f8df600fa08ac279214101d600b804480d302b422540678e2618dc0b38878808b007c005889b004e0114002801f03ce03bc0344045808a001400f81e70016009c39f83aa808b0114005801f0ed50116005801f008a009c2708a7b000a079c2b78a45042e0d8c1ad8a7f02c629da022c005003e002c022804f971213fc5d04045803e00140058bbb1672079c01386d909c22e54034836306ae11bc5de8b4317721b9c18485571d3a20cc2398ba0804f05a400fc01f01a60344045802b0036023437880050ade009c1868e7f002e013c8a990970276019c272914b1bde02f40c885a70a960112033c04f0056006c8a9813b002e3c62027c6f1236a07bc0168017061a035406980d100561bc435d8def0a7643849ac9274804f007c002856f004d007e00f86f12296139c38484e5000a15bc033804f0bee02f40f5807503a21e3410b407582b613fc060404f80ce1bc400f87090b8e452c27384cb09ca1b54002856f0c12013c18681eb22a601c4402846f024604ac6f782330b4e047c0a384ff0296202c3f8807509160e94503407588e228e2027c01f0de2452c273800500ea13fc0ad835703d60d84291804f00bd01d600f86f12296001403384e70182045402f896a80cf007c378914b09ce1c2427280050ade01d40ab85f7017a057c033821682af001400f86f12296139c03a87090b8e139436a856f0c12)))) (q (q (ReplayFast.packedGroup 6 0x445708c610c9a1b7c003800f269600a489b84dd0a26012407c4033804e000400a86ff000612f40258001002a1bfc63080070066404442187070cca000c25e86ff03ce001c1a8869706662b82019c30522f1009e00a80010dfe416c28180c8802b003c00a80e7004d00560078015028a009e4b380158282003a000c00f0072009c00081e7111e00cc00a850b0201005601c85d7002900e60138001001e00e427281e68073009c00a8001001e079c08480390de2452c38493610f0e132c2e385f30066133c217805700b6017c28f815a80bf26344e0833713dd016e32691ff10a2214c3fa870721a24d8c9ab8b4c80b314340194057932a27dc19b89c8804f000400780e7004d011e297923501ee038a013c00f0282009a022c465044d009e01381c2806b0c640e94027801e0054000878706c6017c013800f26c24652013c00f002a1e1c15486d7000218fc013837926c2425c12f8040804f18fc3c382a926c2326c0224001802a009c00080118bea00d2000c027001e005494b8011000224b451a85d70649000600a8047004e003c94b80110096064c22d8000808f003c00a92970022009c53d8a71269631843728047122601bc2898067009313843bd847521be402a023c76b09c2016a000c9131366416c09e85290001009e00a92970ed60054008800f26c2009c02b85ff0c72116c03a8a45269626cc53889130796011c025905b015e025473e8f0a808f26cc2ff81f90dee0db4479809706d60da410f8a77111205fc1349080804f003c9b080150dae00440238bc318fa30c416780270df608bc2fa930f0ab617ac08c92ff0c8e109492989cb02fe1a6c746828c808f00440079361002a1b5c01386fb045e17d4987855b0bd61a9408c92ff0c8e082c07684251046494c183812302fe0c8c53d89b314ee1ef41348765103a42ec0b68618804f009c007801526c2175c4a14027801e4d840088a452696318453d89b314e2466432685d3029a0044007936114e200549a58a7b18c229148cc8027263205e42e993610902151420f83b3057607e410588230f6a04b4543837b0532343494380fd1022149428f8819080a3fda013c38920b5005600a8003003328b427f8a4a802b000c007936114d100460078015002200642ff836108c22d0422c8670803301ec27280ab0326347c03d80ab032604f4272852906c61b5c31f801904f21a2474b871a80331b5c31f9041167a018a00ac00f002a0bd41b080110bfe11642308018802b003c0089297015600541b180270286347a013c357252e04d4024401580224a5c3e1929703860d5c1b180ab252e0abc00a81f9008e09e4344828500b22b0c5878b0b155e2ba40138a9c80b3140c6ef850304f21a2415780471c3203a47098d41004e327a008c00f0022003c02c80030a21016600193610389000604a80af000101260358279202a2f52013c3cb00f1005631f81f906ae0d8c2ae8014804b474c13f401f86c20c42007c00f044100561af826c801f02d40078015278e271200ac00f016a0cfc013801f002a0d8c024836300ae009200ac0df001f02d400784fd0191003e1b180b5001e00540658027009603ec05a400f816a003c04480158106007c013804b002a10c405a40158106005400f80498bfe038401ac20b01fd007e0078a50802b02d400a8035004e012c00f80fa806b007c06580b4803f005405a8027003e015c02580250772009c00a801f00ae009405a804b015a0c02012c5ff03f20bd41ab929b088e0094079869119c61982012c04b0416344c1ab86390bfe3b7c94d81f901ba009402c855d0239007e00a80b50006007c01a809d045e17e437d82f50292302c1158077043900d600a801f016a137c0038027000612f42fc804909e23caa00fc035003d027628280c0806b02d4001803509fa02fa01ac539016a005426f8007004e000c17a835716b600d461c84f11e4e0acc0d14015801e02d404480b5000e137c0078da10e0620ec860809d0df608bc08585f50ab64c3c05585eb0c8e242494080148217000c533409d801e02d408580270a0e13c4510809d2681042e00384df1b421c0c41d87f3000638ec7198de9186e382207fc22f086a1fdc8578a8681c317fc37e86d70c720d5c94d844701c20e5c23d855f069e0e4c02c40e1950e2cf467440578df64b242f880e10df64b242f885eb00ae4c2207ec6e7253e20549434097812e0da458440f38aba0ec2070c22f0bd50376133862107f630b2012c3b302ed003e00780b50676271400780b50676009205ac027016a297a007c00f1322003c06e833f06c6003c607800f260a003c06e80df0d2602ac5308a59013a132c90b40df8006295a06ec00f004e297a055c3630155032e00189c6801f07c400784fd016a03264f883391385030662b8cda817f48ac63140b5804e1212056c4f10139018e2068a86801f0d8c0418693004e02ac27e800f240a137c636869301fd003e34980ab004e003c9c684df242e03f2007c4fd1c4213f434980ab00c6384c2e9864d0d2e20a43dd850709fa003c9748d831cc20ecc15d812325a2094c64f406389fa109c031806f1c2502ae117855b0df61b5c2fa930f08160ff46178451150e0e1c2129384813b032456093ba810713f40018a4a8103000c711407984d2420a03ac35319ea161a037c64d0375014605285050067) (q (ReplayFast.packedGroup 6 0x18341a74021800200a40098017004210240108029004e0602010c001002e0084014802503fe009c00980c5006a10cc00b80da806b004c0ff830d01261afc00b800d041e14dc019c60d05fa046c53d8425022a17b45df40298002008401281ff0c7e0c3400981290125009e01080010de20c34009915303fe024a012d15300010086000800f002b004c00180150033067c534401580261bc405e400f802e0002002c6c1056d0006002800f0002000c00c84e5002a079c36b86410092000c00780050032139400a8001004e00cc10881e7054e212c0fe86d706c6156c1ab8029027a008423d83db086a03c4119802520161acc16d832d02c1009609e800309ca005432086d70e3600943d580070a5100a61088f630052004409c403380020064007800509ca079c00180150dae19041b180270be200cc291846f0e360d8482082e104be026c36480470b560cbc72f4033804e000c00780050032139400a85f10b8e079c00083630dae19042ad86fb006604f401a858303fa0844425802108f60f6c59d83cf004a402c2979365106e00e43898062804b04f42728003002a190436b84cb0e361c4c3d580eb0a5200944744035827a190436b821107be1c6c86e87ab01d614a447480850a3900ce2c1877a8033001400780010032425c0f38357020a000c00780050032425c00a80270df60004320855b0b0e17ac0f3835710961b5c0e5802984661904108855b0b0e1b5c0fe835b0e363b7c48e80290fd21b2c8e48037065e00cc090837904861dba00cc027000a003c000801903ce0d5c082800f004e00640f3800106c6000c00a8641006a0f242778003002a212c261403583ce000c00a86d70c820d5c2e386fb0b120d6c38d82110d921b2c8e490dd0f4200d401887e10b06125424d84cb018604e401f841b020e043c2d585a711221ebc409807f001200cc32986131bfa1ec40f68b0f02fa1e8a018c6cb16462d3c0188dee806b1b2c32083b315420abc01f92390b4e0a740044019800a17cc00193610031009e002800f000200d436b8641004e13940f38363024a00f442582a70e8a0d84008835722d601040e8936c80830494020403d89ca013a013c001006a190436b800f007a212c84b81e706c60a9c013884b212e0f2427784c2804f0d6c38d80270d1224ea01ec001000a003c01e81e7009f03bc306403d800200d432086d7000a003c3c3803d0872149c88c8689009e015c2678b150211013e36b864100934104082403d800a4d84007803d00b2027a01ec00526c200d43c380010c821b5c00783631096010201ac005001e000400184c1002a0d8c84b91510daa13945358609147a18f43c6854b19361c6c16a8a4a800b0004034803d001e01240f382a706c600d4002804f08c619042ad8587123a0d3c08884f3038e0182027c03d001e01a400081fd0092079c15380350422015427983bd006e0d3c231403d8002003c02481e706c600d40348641000a012c027821108c6029c905808f0882033417781cd034a00f45a5812d03061842027c58300d1012601a81ef001e014401a800503de000406c8d68806b00d4034800f03ce1bc48db8035001e02940f386f100d20124386850702020ea42754049801e00d40f3800100d201442c181fd0de2190455a85bf012500d603480350092003c0008d691a9613a410890dd11923072024c069000a00d40008363009613c423181fd026500d6000836300d21904002800f22a20d5c27580a321ba30e4072915a80170d0493a4005801e001402780a4800b000400581fd00020014005878d0c821b5c1438033021a05ba013c279011203d43268700800b001423140218fee00dc34a91c90069007e36b86cd0d8e157c02d4005804e007c00083630016003c01082a90002002c108800f18fe13cc86e88c903fa1b5c2ad8c7502ea00dc368800507b6012413a819b24450086010860d09e60d3c1de806080430d8c10890dd00421d52019c377006501860fe8211006d007e000800b001e009c108847506c6019c0308497003e04e2033c0c32361018e019842d22c1018603082110ab611d432086d710b2472403184930272161c00885a700120bbc14e808e80c700d40fe803680c307bc02a405b8dfa1fdc339803680ab190430681fd1dbe084401b8151002214ac11a403d86c200f41af80a080930f64067403986f20d8441b402984221ed2013c00f004e00a2019ca8d163d00a607d8afe804f00041b1800b0552425c019802706f20d7c12f80290d1200e449d91f700f900ce000836300160aa4013837906be00a4344909704be190429c80330072233449d80b7158e01f201cc0010a4e002a019ce690d1214e4466893b016e145405d8649172d00a615486410aba0a4c02a40278002002c3208c17222e0d843ee8731087200f200ac9c714d1004637e8060801f00041028015000612f40088499001d00560008205002a004493d8001000612fc176927b0006148c0e24015802a08140004015802249ec0404011800208140078003002212fc9b08a2d2552000c00884bf0de21c242e391af0daa000432190c9223206aa008c00f0002000c17485230d060504007c001040a01a2000c001002a1bfc00789130a020322007c001002a000c25e85d700021bfc0018015097a009c0258001002a199400a80010dfe079c00184bd0066) (ReplayFast.packedGroup 5 0x45c08d400f8012000c0008013001e00640f78014803b00440048001003a156c11e401d80060004009800f0022002418680250152006400ac4e51435004600880010026083c0049153002a0c3437e87150e26087c00b80530042007c3c381ff0e2200745668b05018a110c27081d90f6206f43a283350fae054c0b982390fd5007e17e801e80432c6c742401f8e261c4434487e10fd624ec00f83730f6222f4225401f8e221c4c38a8aed17a219345c64015800200440048013264207fc00f823c8023002437e8001061a004c00180110e2a1c44193800f003213948a58be10e8a0cd43eb8153035a12c4259915f1a6a05cc65387a1119a204c49d81db0fd61f8475f81a10b2e08e4168805c8023005400486fd0002004c0018025002e00648a580210e96002437e8001061a0cd4256801100261b6c45283668043000400a80250e9609340004015801e002437e80010026000c7ee8018801300040098015001e00248a3800d0042083c96480270e2a3ba46558b36804f00540108001061a00249648ecb0cea0c9a010c009002a00040018013001e451c00c4009802a00040108009235a0032004c0150002009400780130042083c17e8be105520024013879d0fd6001c08d4027802a1bec010855b00020c3436d8025007e08c4004805304663b2c08986cf0cea45fc21287d48013000400a8021061a009401f8013001e083c17e85a7001200041868015004a00fc2d385c7004208c4154800f1d962d84013881b0b020e5429e83c90026083c01d802900da0cf467789ef0a3e27c2014ca7b02360e7c15a8044804f004c0814021801e005437d8001061a004c0018019004226048a98071007e08cc013811f02a9009e00a8001061a00848a9803f04661bec00980710006003c00c90970872009c38a80310516004c3b68ff2804f005437d80030002004c010807122a6260451680b12551008600180010026003c00c80150df60c3436d80270e224384012803f004210042d091f0804f000c0008013001e006400a86fb004a008404c810326a9008600a8001061a00fc11880030026003c00c86db11f24d84200886d03b20f0c3d8401580020c34009802122a604ac05c86f70de2009c007804b0029009e0148001002600841869153025602e43788981001e005440d802703820cf40264027861a26048a98013025602e437b86f1002a009c06b40298002004c010830d22a604ac05c86f10dee003c00a804b0002004c010830d22a604ac05c86f113020f24000801300420c348a9812b01721bc400786f7002a083c4c0811b05fa13bc425860d00663db484f8cf5177e0fcc84a40278026))) (q (ReplayFast.packedGroup 4 0x22c017802b011a411c1f3805f0166001456d836f21de49d48d4842f027e01441e5854b175a063442d40158002000c94b83d4800f000400180070552004400b800e8023000400192a701aa034c063822f0bea4c3c60582f50561001e00b8006801f217c44d833b10cd001e000801b000e000c01680870429001e0008363000e00240928f5103d5002600080030056006c0078009027d003e1b18003252e000406a92a701a61a4494d92a701aa034c348800918fe13cc98d80d1018e022c04681d71e7a22a438590088013239c48840078002000c94b823700e6006c06390f301a60354068904701160234278854102ca2be47e4887a8007000400188868003000418680090dfa0044193800f236e07fc00a8019000e4b24566845b2279001e0008009003a1b2437e830d0d8e0c9c00887150e22003c0ff80150032014c00b91b7041e004c01082fd0fd6046c003879d0206206c1ed83cf0b6a0004009830d00121bf400e86c9064e014c00887150e22008400781ff002a006400b91b7041e0bf43f5811b000e1e74081881b07b60f3c119836e803303142708442802b00040048011003a1bf4186832700a6003c8db80130042005463f8d6a802b00040048011003a1bf4186832700a6003c0ff8017236e083c00980211302031496482fd0fd6) (q (ReplayFast.packedGroup 3 0x14388871506de1c4c06a808b0056006c046801100121a440928f512536010c03f813f226a2c9438540078002001404880c70116006c0038e8513f1002e00080d101a60014388871506de1b2c35f87130046035401580031bde001c00780110d224a6c0d540078002034c002802d105a0aa411a40058002001c002800b001a1aea005c00b0df646dc001400b861a004c0008003254e035406980d1018e00ac82286bb001a1bdc87782730f0e0cd4258800a800b001c000800307aa1bc48db800700020f5403280d5018e0014272846a800b001c00083d500ca005402b80c70036035406880d3208a000c953868b0dae) (ReplayFast.packedGroup 1 0x80d101a6001438a871106de005c00080030012001c00740098006002c00080d101a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39795 : (runProg 6 (evenMask 217) (s39795,get4 s39795 0) p39795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h95 h100 h104 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7126,(R u1 Z4 1)⟩,⟨(R u82 Z901 82),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1871,(R Z5285 u109 109),Z1871,Z1871⟩,⟨Z2707,(R Z5821 u109 109),Z2707,Z2707⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4022 u12 12) u76 76),Z7671,(R (R Z192 u76 76) u100 100)⟩,⟨Z1072,Z4904,Z1072,Z1072⟩,⟨Z2136,Z5512,Z2136,Z2136⟩,⟨Z2866,Z6080,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),(R Z4494 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,Z5041,Z1232,Z1232⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5637,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u28 Z3091 28),Z6508,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z657,(R (R Z4752 u12 12) u76 76),Z657,Z657⟩,⟨(R u1 Z1672 1),Z5150,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2599 82),(R Z5729 u109 109),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3445,Z6867,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,Z7300,(R u65 Z23 65)⟩,⟨Z917,(R (R Z4856 u12 12) u76 76),Z917,Z917⟩,⟨Z1931,Z5310,Z1931,Z1931⟩,⟨Z2758,(R Z5837 u109 109),Z2758,Z2758⟩⟩,⟨⟨Z289,Z4052,Z7732,Z289⟩,⟨Z1118,Z4942,Z1118,Z1118⟩,⟨Z2196,(R Z5565 u109 109),Z2196,Z2196⟩,⟨(R u104 Z2910 104),Z6204,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z436,Z4578,Z436,Z436⟩,⟨(R u28 Z1291 28),Z5068,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2415,(R Z5663 u100 100),Z2415,Z2415⟩,⟨(R (R Z3232 u61 61) u64 64),Z6664,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4771 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5170 u109 109),Z1723,Z1723⟩,⟨Z2643,Z5759,Z2643,Z2643⟩,⟨Z3522,Z6897,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7417,(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R (R Z4872 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5361 u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2816 126),Z5865,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4998 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,(R Z5593 u100 100),Z2235,Z2235⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4640 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5110,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2452,(R (R Z5685 u100 100) u109 109),Z2452,Z2452⟩,⟨Z3331,Z6733,Z3331,Z3331⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4790 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1762 u100 100),Z5199,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2663,Z5778,Z2663,Z2663⟩,⟨Z3582,Z6965,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3982 u12 12) u76 76),Z7586,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1021 u92 92),(R (R Z4888 u12 12) u76 76),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2076 104),(R Z5390 u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2849,Z6006,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),(R Z4268 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5019,Z1210,Z1210⟩,⟨Z2269,Z5615,Z2269,Z2269⟩,⟨(R u57 Z3020 57),Z6426,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z618,(R (R Z4735 u12 12) u76 76),Z618,Z618⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R Z5130 u100 100) u109 109),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u121 Z2542 121),(R Z5702 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4822 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),(R Z5254 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2679,(R Z5795 u109 109),Z2679,Z2679⟩,⟨Z3653,Z7032,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,Z7169,(R u1 Z10 1)⟩,⟨(R u82 Z905 82),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1895,(R Z5290 u109 109),Z1895,Z1895⟩,⟨(R Z2715 u100 100),(R Z5825 u109 109),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4030 u12 12) u76 76),Z7676,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4913 u109 109),Z1076,Z1076⟩,⟨(R u46 Z2154 46),(R Z5527 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2873,Z6108,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5048,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5645,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6528,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z683,(R (R Z4757 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5155,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5734,Z2613,Z2613⟩,⟨Z3471,Z6878,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,Z7337,(R u65 Z27 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1962 104),Z5333,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2767,Z5846,Z2767,Z2767⟩⟩,⟨⟨Z294,Z4080,Z7813,Z294⟩,⟨(R u7 Z1132 7),(R Z4971 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z5579,Z2212,Z2212⟩,⟨Z2917,Z6224,Z2917,Z2917⟩⟩,⟨⟨(R Z462 u12 12),Z4596,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5072,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2423,(R Z5668 u100 100),Z2423,Z2423⟩,⟨Z3254,Z6694,Z3254,Z3254⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4775 u12 12) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1729,Z5176,Z1729,Z1729⟩,⟨Z2647,(R Z5764 u109 109),Z2647,Z2647⟩,⟨Z3530,Z6911,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3875,Z7466,(R u82 (R u65 Z64 65) 82)⟩,⟨Z989,(R (R (R Z4876 u12 12) u76 76) u109 109),Z989,Z989⟩,⟨(R u71 Z2016 71),(R Z5365 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z5871,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5004 u109 109),Z1182,Z1182⟩,⟨Z2241,(R Z5597 u100 100),Z2241,Z2241⟩,⟨(R u121 Z2959 121),Z6304,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4664,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1464,Z5116,Z1464,Z1464⟩,⟨(R u104 Z2485 104),(R Z5690 u100 100),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨Z788,(R (R Z4794 u12 12) u76 76),Z788,Z788⟩,⟨Z1771,Z5234,Z1771,Z1771⟩,⟨Z2667,Z5782,Z2667,Z2667⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3996 u12 12) u76 76),Z7620,Z141⟩,⟨Z1032,(R (R Z4892 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u104 Z2080 104),(R Z5394 u109 109),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2853,Z6024,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z336 7),Z4288,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1219,Z5027,Z1219,Z1219⟩,⟨(R Z2289 u100 100),Z5621,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u57 Z3032 57),Z6444,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,(R (R Z4740 u12 12) u76 76),Z626,Z626⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z5134 u100 100),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u121 Z2550 121),(R Z5709 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3390,Z6828,Z3390,Z3390⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1820,(R Z5269 u109 109),Z1820,Z1820⟩,⟨Z2683,Z5804,Z2683,Z2683⟩,⟨Z3666,Z7062,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7232,(R u1 Z15 1)⟩,⟨(R u82 Z909 82),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1903,Z5301,Z1903,Z1903⟩,⟨Z2719,(R Z5829 u109 109),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4035 u12 12) u76 76),Z7706,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z4924,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2171,Z5545,Z2171,Z2171⟩,⟨Z2877,Z6148,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5053,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2370 46),Z5650,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6620,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4761 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z5161,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,Z5741,Z2625,Z2625⟩,⟨Z3500,Z6885,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7375,(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R (R Z4864 u12 12) u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1975 u110 110),Z5350,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2800 126),Z5852,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z298,Z4104,Z7828,Z298⟩,⟨(R u7 Z1145 7),Z4980,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,Z5584,Z2222,Z2222⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,(R Z4624 u109 109),Z483,Z483⟩,⟨(R u95 (R u91 Z1385 91) 95),Z5081,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2433,(R Z5673 u100 100),Z2433,Z2433⟩,⟨Z3318,Z6708,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4780 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5181,Z1746,Z1746⟩,⟨Z2655,Z5768,Z2655,Z2655⟩,⟨Z3546,Z6926,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7477,(R u65 Z68 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2022 71),Z5372,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,Z5964,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),Z4180,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1198,Z5009,Z1198,Z1198⟩,⟨Z2245,Z5604,Z2245,Z2245⟩,⟨(R u121 Z2963 121),Z6328,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4694,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u95 Z1485 95),Z5121,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5694 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3357,Z6773,Z3357,Z3357⟩⟩,⟨⟨Z800,(R (R Z4798 u12 12) u76 76),Z800,Z800⟩,⟨Z1789,Z5242,Z1789,Z1789⟩,⟨Z2671,Z5786,Z2671,Z2671⟩,⟨Z3620,Z7016,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4004 u12 12) u76 76) u100 100),Z7628,Z164⟩,⟨Z1046,(R (R Z4896 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z5398,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,Z6036,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5032 u109 109),Z1223,Z1223⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5625 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6468,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4744 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1606,Z5138,Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z5714,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3422,Z6856,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5273,Z1827,Z1827⟩,⟨Z2693,Z5810,Z2693,Z2693⟩,⟨Z3713,Z7075,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,Z7287,(R u65 Z19 65)⟩,⟨(R u82 Z913 82),(R (R Z4850 u12 12) u76 76),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1921 u109 109),Z5306,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5833 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4042 u12 12) u76 76),Z7720,Z269⟩,⟨(R u82 Z1108 82),(R Z4929 u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2186,(R Z5561 u109 109),Z2186,Z2186⟩,⟨(R (R Z2900 u54 54) u64 64),Z6172,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4560 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5063,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2406,(R (R Z5655 u100 100) u109 109),Z2406,Z2406⟩,⟨(R u126 Z3204 126),Z6648,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4765 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5165 u109 109),Z1706,Z1706⟩,⟨Z2634,Z5754,Z2634,Z2634⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7386,Z35⟩,⟨(R u28 Z975 28),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1993 7),(R (R Z5355 u100 100) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z5860,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4120,Z7851,(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4989,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2228,(R Z5589 u100 100),Z2228,Z2228⟩,⟨(R u121 Z2950 121),Z6268,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4632 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1407 28),Z5086,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2448 u109 109),(R (R Z5680 u100 100) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨Z758,(R (R Z4786 u12 12) u76 76),Z758,Z758⟩,⟨Z1758,Z5188,Z1758,Z1758⟩,⟨Z2659,Z5772,Z2659,Z2659⟩,⟨Z3563,Z6939,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3974 u12 12) u76 76),Z7488,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1008 82),(R (R Z4884 u12 12) u76 76),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u104 Z2064 104),Z5380,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2842,Z5984,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),Z4244,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1204,(R Z5013 u109 109),Z1204,Z1204⟩,⟨Z2253,Z5610,Z2253,Z2253⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6404,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z603,Z4722,Z603,Z603⟩,⟨(R u95 Z1581 95),Z5126,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u57 Z2518 57),(R Z5698 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4817 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1803,(R Z5248 u100 100),Z1803,Z1803⟩,⟨Z2675,(R Z5791 u109 109),Z2675,Z2675⟩,⟨Z3645,Z7023,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4014 u12 12) u76 76),Z7663,(R Z188 u76 76)⟩,⟨Z1058,(R (R Z4900 u12 12) u76 76),Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z5409,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2862,Z6056,Z2862,Z2862⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4462,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,Z5036,Z1228,Z1228⟩,⟨(R u46 Z2304 46),(R Z5630 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3058 121),Z6484,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,(R (R Z4748 u12 12) u76 76),Z652,Z652⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5143,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),(R Z5725 u109 109),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3428,Z6862,Z3428,Z3428⟩⟩,⟨⟨(R u82 Z894 82),(R (R Z4834 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1834,(R Z5277 u109 109),Z1834,Z1834⟩,⟨Z2699,(R Z5817 u109 109),Z2699,Z2699⟩,⟨Z3742,Z7105,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7146,(R u1 Z5 1)⟩,⟨(R u82 Z902 82),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1879,(R Z5286 u109 109),Z1879,Z1879⟩,⟨Z2710,(R Z5822 u109 109),Z2710,Z2710⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4024 u12 12) u76 76),Z7672,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z4909 u100 100),Z1073,Z1073⟩,⟨(R u46 Z2137 46),Z5516,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2868,Z6092,Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4496 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1233,Z5045,Z1233,Z1233⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5641,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6510,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4754 u12 12) u76 76),Z663,Z663⟩,⟨(R u1 Z1674 1),Z5151,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u82 Z2602 82),(R Z5730 u109 109),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3446,Z6871,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,Z7301,(R u65 Z24 65)⟩,⟨(R Z938 u27 27),(R (R Z4857 u12 12) u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u46 Z1933 46),Z5311,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2761,Z5841,Z2761,Z2761⟩⟩,⟨⟨Z290,Z4056,Z7799,Z290⟩,⟨(R u82 Z1121 82),(R Z4944 u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2198,Z5575,Z2198,Z2198⟩,⟨Z2911,Z6208,Z2911,Z2911⟩⟩,⟨⟨Z440,Z4580,Z440,Z440⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5069,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2417,(R (R Z5664 u100 100) u109 109),Z2417,Z2417⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6668,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5171 u109 109),Z1724,Z1724⟩,⟨Z2644,(R Z5761 u109 109),Z2644,Z2644⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7428,(R u1 Z42 1)⟩,⟨Z980,(R (R Z4873 u12 12) u76 76),Z980,Z980⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5362 u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2818 126),Z5866,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5000 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2236,(R Z5594 u100 100),Z2236,Z2236⟩,⟨(R u121 Z2956 121),Z6288,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4642 u109 109),Z493,Z493⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5113,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R Z2453 u109 109),(R (R Z5686 u100 100) u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3333,Z6742,Z3333,Z3333⟩⟩,⟨⟨Z782,(R (R (R Z4791 u12 12) u76 76) u109 109),Z782,Z782⟩,⟨Z1763,Z5206,Z1763,Z1763⟩,⟨Z2664,Z5779,Z2664,Z2664⟩,⟨Z3583,Z6974,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3984 u12 12) u76 76),Z7606,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z4889 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5391 u109 109),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2850,Z6008,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),Z4272,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1213,Z5020,Z1213,Z1213⟩,⟨Z2271,Z5616,Z2271,Z2271⟩,⟨(R u57 Z3021 57),Z6428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R (R Z4737 u12 12) u76 76),Z620,Z620⟩,⟨(R u95 (R u91 Z1586 91) 95),(R Z5131 u100 100),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u121 Z2544 121),(R Z5704 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4823 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1815 u100 100),(R Z5256 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z5797,Z2680,Z2680⟩,⟨Z3661,Z7056,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,Z7196,(R u1 Z12 1)⟩,⟨(R u82 Z906 82),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1897,(R Z5291 u109 109),Z1897,Z1897⟩,⟨(R Z2716 u100 100),(R Z5826 u109 109),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4031 u12 12) u76 76),Z7677,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4914,Z1079,Z1079⟩,⟨(R Z2160 u58 58),(R Z5531 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2874,Z6112,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),(R Z4508 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5049,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5647,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6532,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4758 u12 12) u76 76),Z689,Z689⟩,⟨(R u65 Z1694 65),Z5156,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z5735,Z2619,Z2619⟩,⟨Z3472,Z6879,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7347,(R u65 Z28 65)⟩,⟨(R u91 Z945 91),(R (R Z4861 u12 12) u76 76),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u104 Z1963 104),Z5341,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,Z5847,Z2769,Z2769⟩⟩,⟨⟨Z295,(R Z4092 u109 109),Z7817,Z295⟩,⟨(R u7 Z1135 7),Z4972,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,Z5580,Z2217,Z2217⟩,⟨(R u104 Z2920 104),Z6228,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z472,Z4610,Z472,Z472⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5076 u100 100),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2426,(R Z5669 u100 100),Z2426,Z2426⟩,⟨(R u95 Z3255 95),Z6696,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5177,Z1734,Z1734⟩,⟨Z2649,(R Z5765 u109 109),Z2649,Z2649⟩,⟨Z3531,Z6920,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7468,(R u65 Z65 65)⟩,⟨(R u28 Z990 28),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z5366,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2827,Z5872,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z320 71),Z4168,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5005,Z1193,Z1193⟩,⟨Z2242,Z5598,Z2242,Z2242⟩,⟨(R u121 Z2960 121),Z6308,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4668,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5117,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2487,(R Z5691 u100 100),Z2487,Z2487⟩,⟨Z3352,Z6758,Z3352,Z3352⟩⟩,⟨⟨Z794,(R (R Z4795 u12 12) u76 76),Z794,Z794⟩,⟨Z1773,(R Z5235 u100 100),Z1773,Z1773⟩,⟨Z2668,Z5783,Z2668,Z2668⟩,⟨Z3591,Z7010,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3998 u12 12) u76 76),Z7621,Z160⟩,⟨Z1038,(R (R Z4893 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5395 u109 109),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2854,Z6028,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z337 7),Z4304,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1220,(R Z5029 u109 109),Z1220,Z1220⟩,⟨(R (R Z2290 u76 76) u100 100),Z5622,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z3045 121),Z6448,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z628,(R (R Z4741 u12 12) u76 76),Z628,Z628⟩,⟨(R u95 (R u91 Z1597 91) 95),(R Z5135 u100 100),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R u121 Z2551 121),Z5710,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3412,Z6833,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4827 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5270,Z1821,Z1821⟩,⟨Z2684,Z5805,Z2684,Z2684⟩,⟨Z3668,Z7064,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7234,(R u1 Z16 1)⟩,⟨(R u82 Z910 82),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1909,Z5303,Z1909,Z1909⟩,⟨Z2735,(R Z5830 u109 109),Z2735,Z2735⟩⟩,⟨⟨Z247,(R (R Z4036 u12 12) u76 76),Z7712,Z247⟩,⟨(R u82 Z1103 82),(R Z4925 u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2177,Z5549,Z2177,Z2177⟩,⟨Z2878,Z6160,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4528,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5054,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z5651,Z2401,Z2401⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6628,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4762 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5162,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,Z5743,Z2626,Z2626⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7377,(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R (R Z4865 u12 12) u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1977,Z5351,Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z5854,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4108,Z7832,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z4981,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z5586,Z2224,Z2224⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R Z4626 u109 109),Z484,Z484⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5083,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2434,(R Z5676 u100 100),Z2434,Z2434⟩,⟨Z3319,Z6712,Z3319,Z3319⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4782 u12 12) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1755,Z5184,Z1755,Z1755⟩,⟨Z2656,Z5769,Z2656,Z2656⟩,⟨Z3547,Z6928,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3884,Z7478,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1002,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1002,Z1002⟩,⟨(R u71 Z2023 71),(R Z5374 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2837,Z5968,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R Z4208 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1200,Z5010,Z1200,Z1200⟩,⟨Z2247,Z5606,Z2247,Z2247⟩,⟨(R u121 Z2964 121),Z6340,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4709,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u95 Z1487 95),Z5123,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2507,(R Z5695 u100 100),Z2507,Z2507⟩,⟨Z3359,Z6787,Z3359,Z3359⟩⟩,⟨⟨Z804,(R (R Z4813 u12 12) u76 76),Z804,Z804⟩,⟨Z1790,Z5245,Z1790,Z1790⟩,⟨Z2672,Z5787,Z2672,Z2672⟩,⟨Z3632,Z7019,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4008 u12 12) u76 76),Z7632,(R Z165 u12 12)⟩,⟨Z1047,(R (R Z4897 u12 12) u76 76),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z5400,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,Z6040,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),Z4412,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1225,(R Z5033 u109 109),Z1225,Z1225⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5626 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z3055 121),Z6470,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4745 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1623 28),(R Z5140 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5715,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4831 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5274,Z1828,Z1828⟩,⟨Z2694,Z5814,Z2694,Z2694⟩,⟨Z3716,Z7076,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,Z7288,(R u65 Z20 65)⟩,⟨(R u82 Z914 82),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1922 u109 109),Z5307,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5834 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R (R Z4044 u12 12) u76 76),Z7722,Z270⟩,⟨(R u82 Z1109 82),Z4932,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2187 u110 110),(R Z5562 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6176,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4562,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5064,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2407,(R Z5656 u100 100),Z2407,Z2407⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6652,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4766 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5167 u109 109),Z1712,Z1712⟩,⟨Z2635,Z5756,Z2635,Z2635⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7392,(R u1 Z36 1)⟩,⟨Z976,(R (R Z4869 u12 12) u76 76),Z976,Z976⟩,⟨(R u7 Z1995 7),(R Z5356 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z5861,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4121,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),(R Z4991 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,(R (R Z5590 u100 100) u109 109),Z2230,Z2230⟩,⟨(R u121 Z2951 121),Z6270,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4633 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1409 28),Z5087,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2449 u109 109),(R (R Z5682 u100 100) u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨Z762,(R (R (R Z4787 u12 12) u76 76) u100 100),Z762,Z762⟩,⟨(R Z1759 u100 100),Z5190,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2660,Z5773,Z2660,Z2660⟩,⟨Z3564,Z6940,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3976 u12 12) u76 76),Z7572,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1009 82),(R (R Z4885 u12 12) u76 76),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u104 Z2070 104),(R Z5382 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2843,Z5988,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),Z4246,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,Z5014,Z1205,Z1205⟩,⟨Z2254,Z5611,Z2254,Z2254⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6408,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z605,Z4730,Z605,Z605⟩,⟨(R u95 Z1582 95),(R Z5127 u100 100),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u121 Z2535 121),(R Z5699 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3376,Z6812,Z3376,Z3376⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4818 u12 12) u76 76) u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1805,(R (R Z5250 u100 100) u109 109),Z1805,Z1805⟩,⟨Z2676,(R Z5792 u109 109),Z2676,Z2676⟩,⟨Z3647,Z7024,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4016 u12 12) u76 76),Z7665,(R (R Z189 u76 76) u100 100)⟩,⟨Z1067,(R (R Z4901 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u121 Z2123 121),Z5413,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,Z6060,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),(R Z4472 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1229,Z5038,Z1229,Z1229⟩,⟨Z2310,(R Z5631 u109 109),Z2310,Z2310⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6488,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z653,(R (R Z4749 u12 12) u76 76),Z653,Z653⟩,⟨Z1659,Z5146,Z1659,Z1659⟩,⟨(R u82 Z2590 82),(R Z5726 u109 109),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3430,Z6863,Z3430,Z3430⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4835 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1838,Z5278,Z1838,Z1838⟩,⟨Z2701,(R Z5818 u109 109),Z2701,Z2701⟩,⟨Z3752,Z7112,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7167,(R u1 Z6 1)⟩,⟨(R u82 Z903 82),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1893,(R Z5287 u109 109),Z1893,Z1893⟩,⟨(R Z2713 u100 100),(R Z5823 u109 109),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4026 u12 12) u76 76),Z7674,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,Z4910,Z1074,Z1074⟩,⟨(R u46 Z2147 46),Z5519,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2869,Z6100,Z2869,Z2869⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4500 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1234,Z5046,Z1234,Z1234⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5643,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3105,Z6512,Z3105,Z3105⟩⟩,⟨⟨Z679,(R (R Z4755 u12 12) u76 76),Z679,Z679⟩,⟨(R u1 Z1675 1),Z5153,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u82 Z2605 82),(R Z5731 u109 109),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3469,Z6872,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7303,(R u65 Z25 65)⟩,⟨Z940,(R (R Z4858 u12 12) u76 76),Z940,Z940⟩,⟨(R u104 Z1951 104),Z5312,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2764,Z5843,Z2764,Z2764⟩⟩,⟨⟨Z291,Z4068,Z7801,Z291⟩,⟨(R Z1126 u94 94),Z4945,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z5577,Z2207,Z2207⟩,⟨(R u104 Z2914 104),Z6210,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R u82 Z1322 82),Z5070,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2418,(R Z5665 u100 100),Z2418,Z2418⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6672,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4773 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5174,Z1726,Z1726⟩,⟨Z2645,(R Z5762 u109 109),Z2645,Z2645⟩,⟨Z3527,Z6899,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7438,(R u65 Z62 65)⟩,⟨(R u28 Z987 28),(R (R Z4874 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5363,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2821,Z5868,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5002,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,(R Z5595 u100 100),Z2238,Z2238⟩,⟨(R u121 Z2957 121),Z6292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4644 u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5114,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2454,(R Z5688 u100 100),Z2454,Z2454⟩,⟨Z3335,Z6746,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4792 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1764 u100 100),Z5230,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2665,Z5780,Z2665,Z2665⟩,⟨Z3585,Z6976,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3986 u12 12) u76 76),Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R (R Z4890 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5392 u109 109),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2851,Z6016,Z2851,Z2851⟩⟩,⟨⟨Z334,(R Z4282 u109 109),Z334,Z334⟩,⟨Z1215,Z5022,Z1215,Z1215⟩,⟨Z2274,(R Z5617 u109 109),Z2274,Z2274⟩,⟨(R u57 Z3029 57),Z6436,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R (R Z4738 u12 12) u76 76),Z621,Z621⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5132 u100 100),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u121 Z2547 121),(R Z5705 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3386,Z6825,Z3386,Z3386⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4824 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1816 u100 100),(R Z5257 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2681,Z5799,Z2681,Z2681⟩,⟨Z3663,Z7060,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7199,(R u1 Z13 1)⟩,⟨(R u82 Z907 82),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1898,Z5293,Z1898,Z1898⟩,⟨(R Z2717 u100 100),(R Z5827 u109 109),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4032 u12 12) u76 76),Z7682,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z4916,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2164,(R Z5543 u109 109),Z2164,Z2164⟩,⟨Z2875,Z6128,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z398 1),(R Z4512 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5051,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5648,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R Z3121 u92 92),Z6604,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4759 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5157 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z5736,Z2620,Z2620⟩,⟨Z3473,Z6883,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z7370,(R u65 Z29 65)⟩,⟨(R u91 Z948 91),(R (R Z4862 u12 12) u76 76),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u104 Z1966 104),Z5342,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2770,Z5849,Z2770,Z2770⟩⟩,⟨⟨Z296,Z4096,Z7821,Z296⟩,⟨(R u7 Z1139 7),Z4975,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z5581,Z2219,Z2219⟩,⟨(R u104 Z2923 104),Z6232,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z473,Z4612,Z473,Z473⟩,⟨(R u91 Z1381 91),Z5078,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,(R Z5670 u100 100),Z2427,Z2427⟩,⟨(R u95 Z3257 95),Z6700,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4777 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5178,Z1743,Z1743⟩,⟨Z2651,(R Z5766 u109 109),Z2651,Z2651⟩,⟨Z3534,Z6924,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7472,(R u65 Z66 65)⟩,⟨(R u82 Z997 82),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2019 71),Z5369,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,Z5956,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),Z4171,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,Z5006,Z1195,Z1195⟩,⟨Z2243,(R Z5600 u109 109),Z2243,Z2243⟩,⟨(R u121 Z2961 121),Z6324,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4684,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5118,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u104 Z2489 104),(R Z5692 u100 100),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3353,Z6764,Z3353,Z3353⟩⟩,⟨⟨Z798,(R (R Z4796 u12 12) u76 76),Z798,Z798⟩,⟨Z1787,Z5238,Z1787,Z1787⟩,⟨Z2669,Z5784,Z2669,Z2669⟩,⟨Z3613,Z7014,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4000 u12 12) u76 76),Z7622,(R Z162 u12 12)⟩,⟨Z1041,(R (R Z4894 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5396 u109 109),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z2855,Z6030,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R Z4376 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1221,(R Z5030 u109 109),Z1221,Z1221⟩,⟨(R Z2291 u76 76),Z5623,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z3046 121),Z6452,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R (R Z4742 u12 12) u76 76),Z631,Z631⟩,⟨(R u95 (R u91 Z1598 91) 95),(R Z5136 u100 100),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2556,Z5711,Z2556,Z2556⟩,⟨Z3413,Z6835,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4828 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5271,Z1822,Z1822⟩,⟨Z2685,Z5808,Z2685,Z2685⟩,⟨Z3670,Z7070,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7242,(R u1 Z17 1)⟩,⟨(R u82 Z911 82),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1919 u109 109),Z5304,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5831 u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4038 u12 12) u76 76),Z7714,Z267⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨(R Z2183 u110 110),(R Z5559 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2885,Z6162,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4548,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5059,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2402,Z5652,Z2402,Z2402⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4763 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5163,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,Z5751,Z2631,Z2631⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,Z7381,(R u65 Z33 65)⟩,⟨Z966,(R (R Z4866 u12 12) u76 76),Z966,Z966⟩,⟨(R u7 Z1990 7),(R Z5352 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z5855,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4112,Z7849,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z4983 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,(R Z5587 u100 100),Z2225,Z2225⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6252,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z485,(R Z4628 u109 109),Z485,Z485⟩,⟨(R (R u91 Z1391 91) u92 92),Z5084,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2435,(R Z5678 u100 100),Z2435,Z2435⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4783 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5185,Z1756,Z1756⟩,⟨Z2657,Z5770,Z2657,Z2657⟩,⟨Z3548,Z6934,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7483,(R u65 Z70 65)⟩,⟨Z1003,(R (R (R Z4882 u12 12) u76 76) u109 109),Z1003,Z1003⟩,⟨(R u104 Z2058 104),Z5375,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2839,Z5972,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z326 71),Z4236,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,Z5011,Z1202,Z1202⟩,⟨Z2248,Z5608,Z2248,Z2248⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6344,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4712,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1498 u94 94),Z5124,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),(R Z5696 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3372,Z6791,Z3372,Z3372⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,Z5246,Z1791,Z1791⟩,⟨Z2673,Z5788,Z2673,Z2673⟩,⟨Z3642,Z7020,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4010 u12 12) u76 76),Z7637,(R Z166 u12 12)⟩,⟨Z1049,(R (R Z4898 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z5401,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,Z6044,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z362 71),(R Z4438 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1226,(R Z5034 u109 109),Z1226,Z1226⟩,⟨(R u46 Z2297 46),(R Z5628 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3056 121),Z6472,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4746 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5141,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2584 u18 18) u58 58),Z5716,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3425,Z6859,Z3425,Z3425⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z4832 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨Z2696,Z5815,Z2696,Z2696⟩,⟨Z3719,Z7078,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7295,(R u65 Z21 65)⟩,⟨(R u82 Z915 82),(R (R Z4852 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1923 u109 109),Z5308,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2746,(R Z5835 u109 109),Z2746,Z2746⟩⟩,⟨⟨Z287,(R (R Z4046 u12 12) u76 76),Z7727,Z287⟩,⟨(R u82 Z1114 82),Z4935,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2188 u110 110),(R Z5563 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6188,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5065 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2411,(R Z5658 u100 100),Z2411,Z2411⟩,⟨Z3211,Z6660,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4767 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R Z5168 u109 109),Z1714,Z1714⟩,⟨Z2640,Z5757,Z2640,Z2640⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7393,(R u1 Z37 1)⟩,⟨Z977,(R (R Z4870 u12 12) u76 76),Z977,Z977⟩,⟨(R u7 Z1996 7),(R Z5358 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),Z5863,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4123,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1167 71),(R Z4992 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,(R Z5591 u100 100),Z2233,Z2233⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4636 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1412 28),(R Z5107 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2450 u109 109),(R (R Z5683 u100 100) u109 109),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3326,Z6725,Z3326,Z3326⟩⟩,⟨⟨Z774,(R (R Z4788 u12 12) u76 76),Z774,Z774⟩,⟨(R Z1760 u100 100),Z5192,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,Z5776,Z2661,Z2661⟩,⟨Z3568,Z6942,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3978 u12 12) u76 76),Z7576,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1012 82),(R (R Z4886 u12 12) u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u104 Z2071 104),Z5387,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2847,Z6000,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z330 71),Z4252,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1207,Z5015,Z1207,Z1207⟩,⟨Z2256,Z5613,Z2256,Z2256⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨Z609,(R (R Z4733 u12 12) u76 76),Z609,Z609⟩,⟨(R u95 Z1583 95),(R Z5128 u100 100),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2538 121),(R Z5700 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3378,Z6816,Z3378,Z3378⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4819 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1808,(R Z5251 u100 100),Z1808,Z1808⟩,⟨Z2677,(R Z5793 u109 109),Z2677,Z2677⟩,⟨Z3649,Z7025,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7667,(R Z190 u100 100)⟩,⟨Z1070,(R (R Z4902 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u121 Z2125 121),Z5415,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2864,Z6076,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4484 u100 100) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1230,Z5039,Z1230,Z1230⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5635,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6492,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z654,(R (R Z4750 u12 12) u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),Z5148,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2593 82),(R Z5727 u109 109),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3441,Z6865,Z3441,Z3441⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4836 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1841 u40 40),Z5280,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2703,(R Z5819 u109 109),Z2703,Z2703⟩,⟨Z3754,Z7116,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7168,(R u1 Z7 1)⟩,⟨(R u82 Z904 82),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1894,(R Z5288 u109 109),Z1894,Z1894⟩,⟨Z2714,(R Z5824 u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4028 u12 12) u76 76),Z7675,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z4911,Z1075,Z1075⟩,⟨Z2151,Z5520,Z2151,Z2151⟩,⟨Z2872,Z6104,Z2872,Z2872⟩⟩,⟨⟨Z387,(R Z4504 u100 100),Z387,Z387⟩,⟨Z1235,Z5047,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5644,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R Z3118 u128 128),Z6524,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z680,(R (R (R Z4756 u12 12) u76 76) u100 100),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5154,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z5733,Z2607,Z2607⟩,⟨Z3470,Z6873,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,Z7326,(R u65 Z26 65)⟩,⟨(R Z942 u27 27),(R (R Z4859 u12 12) u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1954 104),(R Z5332 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2766,Z5844,Z2766,Z2766⟩⟩,⟨⟨Z293,(R Z4076 u100 100),Z7806,Z293⟩,⟨Z1129,Z4969,Z1129,Z1129⟩,⟨Z2210,Z5578,Z2210,Z2210⟩,⟨(R u104 Z2916 104),Z6212,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R Z461 u12 12),Z4586,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5071,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2420,(R Z5667 u100 100),Z2420,Z2420⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6692,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4774 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1727,Z5175,Z1727,Z1727⟩,⟨Z2646,(R Z5763 u109 109),Z2646,Z2646⟩,⟨Z3528,Z6900,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7462,(R u65 Z63 65)⟩,⟨(R u28 Z988 28),(R (R Z4875 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5364,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2825,Z5869,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),Z4148,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5003,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2239,(R Z5596 u100 100),Z2239,Z2239⟩,⟨(R u121 Z2958 121),Z6300,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4648 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R Z5115 u100 100),Z1447,Z1447⟩,⟨Z2461,(R Z5689 u100 100),Z2461,Z2461⟩,⟨Z3341,Z6748,Z3341,Z3341⟩⟩,⟨⟨Z787,(R (R Z4793 u12 12) u76 76),Z787,Z787⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨Z2666,Z5781,Z2666,Z2666⟩,⟨Z3586,Z6980,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3988 u12 12) u76 76),Z7614,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z4891 u12 12) u76 76),Z1027,Z1027⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5393 u109 109),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2852,Z6020,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5026,Z1217,Z1217⟩,⟨Z2280,Z5618,Z2280,Z2280⟩,⟨(R u57 Z3030 57),Z6440,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,(R (R (R Z4739 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨(R u95 (R u91 Z1591 91) 95),(R Z5133 u100 100),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u121 Z2548 121),(R Z5706 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3388,Z6827,Z3388,Z3388⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4825 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1817,(R Z5260 u109 109),Z1817,Z1817⟩,⟨Z2682,Z5800,Z2682,Z2682⟩,⟨Z3665,Z7061,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7221,(R u1 Z14 1)⟩,⟨(R u82 Z908 82),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1900,Z5295,Z1900,Z1900⟩,⟨(R Z2718 u100 100),(R Z5828 u109 109),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4034 u12 12) u76 76),Z7683,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z4919,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2166,Z5544,Z2166,Z2166⟩,⟨Z2876,Z6146,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z415 65),Z4516,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5649,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6608,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4760 u12 12) u76 76) u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5158,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z5737,Z2623,Z2623⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7371,(R u65 Z30 65)⟩,⟨(R u91 Z952 91),(R (R Z4863 u12 12) u76 76),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1969,Z5345,Z1969,Z1969⟩,⟨Z2771,Z5851,Z2771,Z2771⟩⟩,⟨⟨Z297,Z4100,Z7827,Z297⟩,⟨(R u7 Z1141 7),Z4977,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z5583,Z2220,Z2220⟩,⟨(R Z2926 u128 128),Z6236,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z476,Z4616,Z476,Z476⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5080 u109 109),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2432,(R (R Z5672 u100 100) u109 109),Z2432,Z2432⟩,⟨(R Z3258 u128 128),Z6704,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4779 u12 12) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1744,Z5180,Z1744,Z1744⟩,⟨Z2652,(R Z5767 u109 109),Z2652,Z2652⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3882,Z7476,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z999 82),(R (R (R Z4879 u12 12) u76 76) u109 109),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2021 71),Z5371,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z5960,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),Z4176,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z5008,Z1197,Z1197⟩,⟨Z2244,Z5601,Z2244,Z2244⟩,⟨(R u121 Z2962 121),Z6326,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4693,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u95 Z1484 95),Z5120,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u104 Z2498 104),(R Z5693 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3355,Z6772,Z3355,Z3355⟩⟩,⟨⟨Z799,(R (R Z4797 u12 12) u76 76),Z799,Z799⟩,⟨Z1788,(R Z5239 u109 109),Z1788,Z1788⟩,⟨Z2670,Z5785,Z2670,Z2670⟩,⟨Z3616,Z7015,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7627,(R Z163 u12 12)⟩,⟨Z1044,(R (R Z4895 u12 12) u76 76),Z1044,Z1044⟩,⟨Z2083,Z5397,Z2083,Z2083⟩,⟨Z2856,Z6032,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5031 u109 109),Z1222,Z1222⟩,⟨(R (R Z2292 u76 76) u100 100),Z5624,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z3047 121),Z6464,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z646,(R (R (R Z4743 u12 12) u76 76) u109 109),Z646,Z646⟩,⟨(R u95 Z1603 95),(R Z5137 u100 100),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2560,Z5712,Z2560,Z2560⟩,⟨Z3415,Z6837,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4829 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5272,Z1826,Z1826⟩,⟨Z2686,Z5809,Z2686,Z2686⟩,⟨Z3712,Z7074,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z7274,(R u1 Z18 1)⟩,⟨(R u82 Z912 82),(R (R Z4849 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1920,Z5305,Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5832 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4040 u12 12) u76 76),Z7719,Z268⟩,⟨Z1106,Z4928,Z1106,Z1106⟩,⟨(R Z2185 u110 110),(R Z5560 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6168,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4556,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5060,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2404,(R Z5653 u100 100),Z2404,Z2404⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z705,(R (R Z4764 u12 12) u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5164,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z5753 u109 109),Z2632,Z2632⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7384,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4867 u12 12) u76 76),Z970,Z970⟩,⟨(R u7 Z1992 7),(R Z5353 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z5858,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,Z7850,(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,(R Z5588 u100 100),Z2226,Z2226⟩,⟨(R u121 Z2949 121),Z6264,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,(R Z4630 u109 109),Z486,Z486⟩,⟨(R u28 Z1405 28),Z5085,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2444,(R Z5679 u100 100),Z2444,Z2444⟩,⟨Z3322,Z6714,Z3322,Z3322⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4785 u12 12) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1757,Z5187,Z1757,Z1757⟩,⟨Z2658,Z5771,Z2658,Z2658⟩,⟨Z3550,Z6938,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3895 u12 12) u76 76),Z7484,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1006,(R (R Z4883 u12 12) u76 76),Z1006,Z1006⟩,⟨(R u104 Z2059 104),Z5376,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2840,Z5980,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z327 71),Z4240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,Z5012,Z1203,Z1203⟩,⟨Z2250,(R Z5609 u109 109),Z2250,Z2250⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6348,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,Z4714,Z599,Z599⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5125,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u57 Z2512 57),(R Z5697 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3373,Z6806,Z3373,Z3373⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4816 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1802,(R Z5247 u100 100),Z1802,Z1802⟩,⟨Z2674,(R Z5789 u109 109),Z2674,Z2674⟩,⟨Z3644,Z7021,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4012 u12 12) u76 76),Z7661,Z179⟩,⟨Z1053,(R (R Z4899 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u121 Z2117 121),Z5402,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,Z6052,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z363 71),(R Z4440 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1227,(R Z5035 u109 109),Z1227,Z1227⟩,⟨(R u46 Z2299 46),(R Z5629 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6480,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4747 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u95 Z1640 95),Z5142,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5722,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3427,Z6861,Z3427,Z3427⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z4833 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1833,Z5276,Z1833,Z1833⟩,⟨Z2697,Z5816,Z2697,Z2697⟩,⟨Z3722,Z7101,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7299,(R u65 Z22 65)⟩,⟨(R u82 Z916 82),(R (R Z4854 u12 12) u76 76),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1924,Z5309,Z1924,Z1924⟩,⟨Z2757,(R Z5836 u109 109),Z2757,Z2757⟩⟩,⟨⟨Z288,(R (R Z4048 u12 12) u76 76),Z7728,Z288⟩,⟨(R u82 Z1115 82),Z4941,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2189,(R Z5564 u109 109),Z2189,Z2189⟩,⟨(R u104 Z2907 104),Z6192,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4568,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5066,Z1288,Z1288⟩,⟨Z2413,(R Z5661 u100 100),Z2413,Z2413⟩,⟨Z3228,Z6662,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4768 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,(R Z5169 u109 109),Z1715,Z1715⟩,⟨Z2642,Z5758,Z2642,Z2642⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7397,(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R (R Z4871 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),(R Z5360 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),Z5864,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4124,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4997 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2234,(R Z5592 u100 100),Z2234,Z2234⟩,⟨(R u121 Z2954 121),Z6280,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4638 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5108,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R Z2451 u109 109),(R (R Z5684 u100 100) u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3328,Z6732,Z3328,Z3328⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4789 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1761 u100 100),(R Z5196 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2662,Z5777,Z2662,Z2662⟩,⟨Z3581,Z6944,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3980 u12 12) u76 76),Z7582,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1015,(R (R Z4887 u12 12) u76 76),Z1015,Z1015⟩,⟨(R u104 Z2072 104),Z5389,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2848,Z6004,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),Z4264,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1209,Z5018,Z1209,Z1209⟩,⟨Z2259,Z5614,Z2259,Z2259⟩,⟨(R u57 Z3019 57),Z6424,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z615,(R (R Z4734 u12 12) u76 76),Z615,Z615⟩,⟨(R u95 (R u91 Z1584 91) 95),(R Z5129 u100 100),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u121 Z2541 121),(R Z5701 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3382,Z6817,Z3382,Z3382⟩⟩,⟨⟨Z811,(R (R Z4821 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1813 u100 100),(R Z5253 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,(R Z5794 u109 109),Z2678,Z2678⟩,⟨Z3651,Z7031,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7669,(R (R Z191 u76 76) u100 100)⟩,⟨Z1071,(R (R Z4903 u12 12) u76 76),Z1071,Z1071⟩,⟨(R Z2131 u109 109),Z5417,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2865,Z6078,Z2865,Z2865⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4492 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1231,Z5040,Z1231,Z1231⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5636,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3071,Z6504,Z3071,Z3071⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4751 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1666 1),(R Z5149 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2596 82),(R Z5728 u109 109),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3443,Z6866,Z3443,Z3443⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z4837 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1843 u40 40),Z5283,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2705,(R Z5820 u109 109),Z2705,Z2705⟩,⟨Z3756,Z7122,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39795 ok39795)
