import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s47066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 958563) (lf 90117) (lf 90117)) (node (lf 88521223397525) (lf 139648178413592) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 1144016572013559860) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 6125039683181291503624) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 106507) (lf 3260681) (lf 106507) (lf 106507)) (node (lf 56627600613411) (lf 15301640203) (lf 56627600613411) (lf 56627600613411)) (node (lf 46734412128323) (lf 8412670162993851039802) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195735) (lf 8560181039900245147660) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 14027071633) (lf 3359035) (lf 14027071633) (lf 14027071633)) (node (lf 6862972516324592599178) (lf 7822230220953321111580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 8265123241897275113548) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029942616135) (lf 8560145022098342395936) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 963870386017198214) (lf 3440993) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 797232803100295312) (lf 1035920280117641256) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132506252353681) (lf 131956831289446) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411962059) (lf 1071961172301348926) (lf 131407411962059) (lf 131407411962059)))) (node (node (node (lf 1138823) (lf 958565) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 11543830572) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454618) (lf 8043735278220454035508) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441764505) (lf 855758700554993672) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 112711552868493) (lf 3277079) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322021408760414342) (lf 8412417942723020161048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 125356808634426) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018337) (lf 8191291198819703324692) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (node (lf 11068316686594672459788) (lf 954848888547246108) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 1144037464882282580) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407277777063) (lf 972886377069330468) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 48930482233353) (lf 3342697) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550856883) (lf 126455112319016) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 855768599447978010) (lf 14698602707) (lf 14698602707)) (node (lf 13503521126143666995246) (lf 972891874627551300) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1409392645) (lf 1007675) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 12214951990) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341807) (lf 1144037462734798900) (lf 4228341807) (lf 4228341807)) (node (lf 104576584816600607743361050) (lf 8560262102494514708488) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 10201137176) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 1035944469373550664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101206689) (lf 8560145016600784257046) (lf 15101206689) (lf 15101206689))) (node (node (lf 117110136283283) (lf 3391821) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 8486484144393913319452) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 972861642219094152) (lf 3457393) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499191) (lf 1144014372453400620) (lf 1499191) (lf 1499191)) (node (lf 118761551708308) (lf 972881981371777086) (lf 118761551708308) (lf 118761551708308)) (node (lf 140203773485263) (lf 8560289163674697580624) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1122313) (lf 2089201) (lf 1122313) (lf 1122313)) (node (lf 15235080355) (lf 1026937272333533268) (lf 15235080355) (lf 15235080355)) (node (lf 499761) (lf 8265096208204882935862) (lf 499761) (lf 499761)) (node (lf 6510321693) (lf 8559955859918876213260) (lf 6510321693) (lf 6510321693))) (node (node (lf 2214731789) (lf 3309867) (lf 2214731789) (lf 2214731789)) (node (lf 1044931881915957384) (lf 8855446045267516456984) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485861384) (lf 15033172040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772442787) (lf 8781505947684724785178) (lf 15772442787) (lf 15772442787))) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 774711499716657192) (lf 3288703017) (lf 3288703017)) (node (lf 62127843434569) (lf 128657491050586) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506789404841) (lf 8781650071668893925418) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 981870491076804746) (lf 3416479) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 135802505322647) (lf 123156845821996) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 5903588682303826657288) (lf 119311441748119) (lf 119311441748119)) (lf 1657386792662138928)))) (node (node (node (node (lf 155659) (lf 1007699) (lf 155659) (lf 155659)) (node (lf 720662262378037388) (lf 1026906486007955484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115739) (lf 1008905279020531764) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348821) (lf 7674566185375712411656) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1155211) (lf 3195149) (lf 1155211) (lf 1155211)) (node (lf 88859811120682653817520134) (lf 15436177510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 116560715481146) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862871) (lf 8191048004439824875540) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695749628042) (lf 8412526031313100505116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 123158993305676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808365607) (lf 972865486348386336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1677910037) (lf 3539297) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026295952) (lf 7822338313941447966760) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966672) (lf 17047617648) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 130857656139978) (lf 7969930293024530235454) (lf 130857656139978) (lf 130857656139978)))) (node (node (node (lf 1204363) (lf 7986798679) (lf 1204363) (lf 1204363)) (node (lf 53328528793629) (lf 954862086109429812) (lf 53328528793629) (lf 53328528793629)) (node (lf 499771) (lf 8634031088580233429044) (lf 499771) (lf 499771)) (node (lf 1008925627905638552) (lf 891787497708224520) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112711552966797) (lf 3195163) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663461) (lf 94568200896536) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 1144042960695672890) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738600517664) (lf 7010456384819777716246) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 46731190509587) (lf 3260743) (lf 46731190509587) (lf 46731190509587)) (node (lf 96768634470540) (lf 10469572636) (lf 96768634470540) (lf 96768634470540)) (node (lf 13960323274) (lf 1144039663905570900) (lf 13960323274) (lf 13960323274)) (node (lf 131407143526599) (lf 1044957166320730148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84122774184073) (lf 3457387) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 6862999537914772619308) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 972865488294707232) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 1044953867785797700) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 9463472261) (lf 1711434936395464764) (lf 9463472261) (lf 9463472261)) (node (lf 123156108116120) (lf 12483387450) (lf 123156108116120) (lf 123156108116120)) (node (lf 140200551866551) (lf 1144039661758087220) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1187979) (lf 3195173) (lf 1187979) (lf 1187979)) (node (lf 3288670217) (lf 112160387203096) (lf 3288670217) (lf 3288670217)) (node (lf 48933703852101) (lf 1026938369496236104) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181475939) (lf 1044917583901917206) (lf 7181475939) (lf 7181475939))) (node (node (lf 99516071190661) (lf 3178833) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 8634085118581622439964) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 128657222615126) (lf 7449862223) (lf 7449862223)) (node (lf 57731273498665) (lf 855777392252665898) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986470967) (lf 1144016571476688940) (lf 7986470967) (lf 7986470967)) (node (lf 1761367) (lf 936857581996605510) (lf 1761367) (lf 1761367)) (lf 9372026984762366017742))) (node (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 720652910756888588) (lf 1826911) (lf 1826911))) (node (node (lf 5435957257) (lf 3457325) (lf 5435957257) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 126454038577176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 15704342600) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139018789) (lf 8560036935707285307424) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 47832447000599) (lf 3391835) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672337) (lf 8412490009113151242280) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 125359358771296) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461608) (lf 891809487940780080) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161174) (lf 131952938975276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415303) (lf 5534689829625983565832) (lf 135804250415303) (lf 135804250415303)) (lf 16175194345)))) (node (node (node (node (lf 548883) (lf 111830139851395718072385586) (lf 548883) (lf 548883)) (node (lf 87971467526284) (lf 810740300963545128) (lf 87971467526284) (lf 87971467526284)) (node (lf 94905178124558541550665754) (lf 139650056912948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348761) (lf 792708304429416456) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1155085) (lf 3244303) (lf 1155085) (lf 1155085)) (node (lf 127004935774371) (lf 16107233392) (lf 127004935774371) (lf 127004935774371)) (node (lf 55531042021381) (lf 119859250413626) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202699579599) (lf 7305631310497920057364) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 100066027552796) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 128656551526476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108203214782563847118798918) (lf 792724797103849508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 48930482233367) (lf 3457381) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 8412670153098246389800) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 720652914045222924) (lf 5839167571) (lf 5839167571)) (node (lf 1071985919098699946) (lf 8781623061066245931070) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 1597587) (lf 17114783975) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 12080021511) (lf 53328528777241) (lf 53328528777241)) (node (lf 499765) (lf 117659824472116) (lf 499765) (lf 499765)) (node (lf 123159866671256) (lf 7674737322161552801800) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 7527046286980976582794) (lf 3326235) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288670247) (lf 100065759117336) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865442438) (lf 981896874993221704) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15101321433) (lf 8560036930209727168534) (lf 15101321433) (lf 15101321433))) (node (node (lf 46732801155093) (lf 3424585) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 13758972044) (lf 1144042962440503380) (lf 13758972044) (lf 13758972044)) (node (lf 135805726941351) (lf 8560081975002093977638) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 119307280507017) (lf 3244399) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187605) (lf 8043591158634331406380) (lf 3557187605) (lf 3557187605)) (node (lf 51132995510293) (lf 999890384593862694) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090799) (lf 7969930297422576746566) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 73735) (lf 17114718431) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 128652189450312) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044470) (lf 1144042960293019700) (lf 139650796044470) (lf 139650796044470)) (node (lf 120410617757850) (lf 6493920523659648335884) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1433739) (lf 3227943) (lf 1433739) (lf 1433739)) (node (lf 97318121824393) (lf 8265105198911463276568) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166948361) (lf 1008926169741606984) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504023779) (lf 7010483408616565243930) (lf 15504023779) (lf 15504023779))) (node (node (lf 117108525670533) (lf 3375445) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452267) (lf 8855464061865049227292) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8634085152666482901082) (lf 16040730831) (lf 16040730831)) (node (lf 62129454227497) (lf 8781505956480817807402) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 85231410240267290920763402) (lf 3539315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 11543314476) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 972891876976427088) (lf 52232641470535) (lf 52232641470535)) (lf 9372026984762097385646))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528357437477) (lf 139652338728971) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570617411) (lf 131953610063926) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001999) (lf 8560054939110678544396) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9731940489) (lf 3211569) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 17046896664) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 7896161338824648720460) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13134604255219358924836) (lf 7969786161343779700768) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 84023517546408279848181766) (lf 3162463) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 100066832859176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 1144042963245809760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 61030076801099) (lf 7969885249331675054128) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 15944730714125) (lf 702645113813434392) (lf 15944730714125) (lf 15944730714125)) (node (lf 450613) (lf 837768491569725492) (lf 450613) (lf 450613)) (node (lf 118211661586583) (lf 5903633718300100444168) (lf 118211661586583) (lf 118211661586583)) (lf 16175194289)))) (node (node (node (node (lf 1138821) (lf 1859795) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 139649251344395) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 8855355988668131672116) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 8560054936911655288840) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 81000834017446539126980612) (lf 3522835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 6641530511643681980440) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 1144037463137452090) (lf 56630687883331) (lf 56630687883331)) (node (lf 1144037465621446862) (lf 8781397857995132813332) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 26941055082509) (lf 8412553052910864777244) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8265123246295321624660) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608643271) (lf 104458168549412) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214797333) (lf 3424615) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 8486511172588747358248) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 792710508485935116) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897103) (lf 972886377069330500) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 872488965) (lf 16577781943) (lf 872488965) (lf 872488965)) (node (lf 6509830161) (lf 100064618414134) (lf 6509830161) (lf 6509830161)) (node (lf 4094074909) (lf 119858847760436) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 8560199052099731406856) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 647185) (lf 3473693) (lf 647185) (lf 647185)) (node (lf 7046766631) (lf 918817891968155672) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 13690830920) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321377) (lf 855766397136388118) (lf 15101321377) (lf 15101321377))) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 8634058128869695373398) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394278) (lf 8560145025396877279270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 119307817394313) (lf 3342703) (lf 119307817394313) (lf 119307817394313)) (node (lf 1482930) (lf 8855247897879028072492) (lf 1482930) (lf 1482930)) (node (lf 102762974726246480931749908) (lf 936845487771353136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735727) (lf 8781623065464292442182) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1122439) (lf 140204310388927) (lf 1122439) (lf 1122439)) (node (lf 3422871587) (lf 954875280517398604) (lf 3422871587) (lf 3422871587)) (node (lf 4228358193) (lf 102266795671606) (lf 4228358193) (lf 4228358193)) (node (lf 6241869901) (lf 7453151215494289850380) (lf 6241869901) (lf 6241869901))) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 96768366002312) (lf 119856968712216) (lf 96768366002312) (lf 96768366002312)) (node (lf 57729796874249) (lf 14630469704) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772475619) (lf 855768596159643674) (lf 15772475619) (lf 15772475619))) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 128653330300956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 8855464095949909688410) (lf 14966972615) (lf 14966972615)) (node (lf 13282128667113555558440) (lf 8560181056392919564330) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 1144030865128063020) (lf 105015642841239) (lf 105015642841239)) (node (lf 103366625961301253300994070) (lf 1044957167595880542) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 62129856913457))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 55528894275589) (lf 15033491552) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 981886979388538938) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 7674701295563557027852) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 10805715081) (lf 3424565) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 7822194192156302082076) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 8855392030659290234956) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876194) (lf 7305766425083811184672) (lf 1876194) (lf 1876194))) (node (node (lf 118209782145171) (lf 3318163) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318390276241) (lf 918826688061177896) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573325) (lf 128658162139236) (lf 123709085573325) (lf 123709085573325)) (node (lf 13355992209000575549482) (lf 909831583300091966) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 85837127663781805736280084) (lf 954846692946640920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 434217) (lf 8412553066105004310580) (lf 434217) (lf 434217)) (node (lf 135804116066455) (lf 7674521149379438624776) (lf 135804116066455) (lf 135804116066455)) (lf 132506789224625))))) (node (node (node (node (node (lf 155653) (lf 958547) (lf 155653) (lf 155653)) (node (lf 88521223397517) (lf 810733703893778460) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638710399003) (lf 918833285130944564) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 7010483398720960593928) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 221195) (lf 3293449) (lf 221195) (lf 221195)) (node (lf 56628540153895) (lf 15301959780) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042021443) (lf 8486457139288823463994) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195727) (lf 5903633724897170210836) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 14027202705) (lf 3391803) (lf 14027202705) (lf 14027202705)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 119860458373196) (lf 129206509461699) (lf 129206509461699)) (node (lf 61029942616103) (lf 8781505950983259668512) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 963870385950048390) (lf 3473761) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1080961229026328744) (lf 1053934678895558696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898670284) (lf 17047535718) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411962027) (lf 7674737351848366751806) (lf 131407411962027) (lf 131407411962027)))) (node (node (node (lf 1204359) (lf 958549) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 11543863340) (lf 6375596055) (lf 6375596055)) (node (lf 104466155389082) (lf 8265096207105371308084) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509721) (lf 7305766411889671651336) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 95118293049477) (lf 3293463) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707362447494) (lf 8486204919017992585240) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821735768159698950) (lf 1144039662160740410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 8191327227616722354196) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 1008892084880998428) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052438445024641036) (lf 8486529211176512684116) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 135805324288199) (lf 1071965570347876388) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5972959257) (lf 3359083) (lf 5972959257) (lf 5972959257)) (node (lf 12282388643) (lf 128654135607336) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 792721503199559712) (lf 14430134467) (lf 14430134467)) (node (lf 110620845065368920025317422) (lf 999913472794427460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 2483134469) (lf 1007709) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 139650191679542) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341791) (lf 8486529193584326639668) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 8781695088973470040072) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647199) (lf 3244321) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 7822338305145354944536) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745223) (lf 1080980466318344264) (lf 57730333745223) (lf 57730333745223)) (node (lf 1013431976446263456) (lf 8781505945485701529622) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 86321931657349) (lf 3440973) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449600047) (lf 119857237147676) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1144039664039788630) (lf 7449731147) (lf 7449731147)) (node (lf 1908841) (lf 7674755353052736733222) (lf 1908841) (lf 1908841))) (node (node (lf 972865490711134344) (lf 3482023) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309043) (lf 8043618180232095678508) (lf 4228309043) (lf 4228309043)) (node (lf 118761551708308) (lf 114357464334404) (lf 118761551708308) (lf 118761551708308)) (node (lf 140203773485231) (lf 8781695128555888640080) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 22541666164741) (lf 2089185) (lf 22541666164741) (lf 22541666164741)) (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 499745) (lf 116560447045686) (lf 499745) (lf 499745)) (node (lf 6241820749) (lf 8781316788803793485836) (lf 6241820749) (lf 6241820749))) (node (node (lf 5435957261) (lf 3326251) (lf 5435957261) (lf 5435957261)) (node (lf 127555161366664) (lf 123155503644696) (lf 127555161366664) (lf 127555161366664)) (node (lf 1663051) (lf 15301640264) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 936833390257668122) (lf 1876069) (lf 1876069))) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 26941055115281) (lf 7822194198753371848744) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192783) (lf 1144042962843156570) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789388457) (lf 855780690787549232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 981886983818403978) (lf 3441021) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 135801968320663) (lf 125355869110316) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 630578717038575624) (lf 122610110881991) (lf 122610110881991)) (lf 1657386792661942320)))) (node (node (node (node (lf 286731) (lf 811091) (lf 286731) (lf 286731)) (node (lf 87971467575444) (lf 1053928083772227612) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638576050203) (lf 1035926877187407924) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 7969714090555602108424) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1269899) (lf 3244301) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 15704580202) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530236715013) (lf 1144030866067587130) (lf 55530236715013) (lf 55530236715013)) (node (lf 122610245099727) (lf 6493974571253223391252) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 8633886960198017777692) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1144037464345411660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 56631493189671) (lf 999887084515262496) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 48929945346069) (lf 3375461) (lf 48929945346069) (lf 48929945346069)) (node (lf 1080961228892078224) (lf 8412634124301227360296) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080987069898670224) (lf 936823497136144392) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 130857656139946) (lf 8560226103384309628990) (lf 130857656139946) (lf 130857656139946)))) (node (node (node (lf 1335435) (lf 7986798647) (lf 1335435) (lf 1335435)) (node (lf 6509830175) (lf 1008905281637974068) (lf 6509830175) (lf 6509830175)) (node (lf 4094124085) (lf 8855392017465150701620) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905638552) (lf 936823494653018120) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 6346382602072256233604) (lf 3244315) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2751782949) (lf 1144008873553002520) (lf 2751782949) (lf 2751782949)) (node (lf 963883583311200390) (lf 131953878499386) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 12986944728738600452128) (lf 7010483406417541988374) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 46732801122323) (lf 3293511) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611226252) (lf 7822338307344378200092) (lf 11611226252) (lf 11611226252)) (node (lf 114362968260748) (lf 126458065109076) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407143526567) (lf 7453250308979743342630) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 119307280507029) (lf 3506539) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 810742495758942252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 1044923082735419424) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 1044957166320730180) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 10000343173) (lf 17114783983) (lf 10000343173) (lf 10000343173)) (node (lf 123156108116112) (lf 139650460115002) (lf 123156108116112) (lf 123156108116112)) (node (lf 140200551866543) (lf 126455917625396) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489244874) (lf 666609713080860684) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1187975) (lf 3309861) (lf 1187975) (lf 1187975)) (node (lf 7046832169) (lf 1144026465739309080) (lf 7046832169) (lf 7046832169)) (node (lf 57729796874309) (lf 1053959967663112264) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181492323) (lf 7674737329858134196246) (lf 7181492323) (lf 7181492323))) (node (node (lf 117108257235077) (lf 3211601) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 123155772080156) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 1144042962574721110) (lf 14027448523) (lf 14027448523)) (node (lf 62129454243913) (lf 7453340383171314171946) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 32437539397651) (lf 3424627) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691307031) (lf 954857684640268332) (lf 3691307031) (lf 3691307031)) (node (lf 52232775721031) (lf 972886379418288198) (lf 52232775721031) (lf 52232775721031)) (lf 9372026984762366017710))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528357404707) (lf 14228217940) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7305631306099873546252) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 3288604689) (lf 3506477) (lf 3288604689) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 128653061865496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 139653681070152) (lf 58829979639883) (lf 58829979639883)) (node (lf 13134604255219359170628) (lf 7674611234566125731872) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 94569274638376) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 1144039664710877280) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957033582760) (lf 936845484885573680) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 18143888236565) (lf 3383707) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 17047060524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441649815) (lf 5682263782215928414216) (lf 119311441649815) (lf 119311441649815)) (lf 132507192074449)))) (node (node (node (node (lf 548899) (lf 2023651) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 11275395112) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550600218) (lf 7822338320538517733428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106505241) (lf 7010510420318724866056) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 42334217805837) (lf 3260687) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059377319) (lf 16107266160) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 1144034164602519610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708973774) (lf 7674566191972782178324) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 33538124898341) (lf 837755297430192156) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 1044926379994693668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1677910025) (lf 3506533) (lf 1677910025) (lf 1677910025)) (node (lf 3959873587) (lf 116559507521576) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 720652914447876108) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 8560289153779092930622) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597603) (lf 17114783959) (lf 1597603) (lf 1597603)) (node (lf 53328528777233) (lf 12080701492) (lf 53328528777233) (lf 53328528777233)) (node (lf 499757) (lf 8265123228703135580212) (lf 499757) (lf 499757)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139))) (node (node (lf 7527046286980775231620) (lf 3375389) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786663433) (lf 1144014371111223320) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 1008918473160097864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 7453250300183650320406) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 8265096193911231774748) (lf 3288719399) (lf 3288719399)) (node (lf 13960323212) (lf 131955623329876) (lf 13960323212) (lf 13960323212)) (node (lf 131407143297191) (lf 855775193229410342) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 88520954912905) (lf 3260783) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074917) (lf 8264952087519248678956) (lf 4094074917) (lf 4094074917)) (node (lf 102762974726248130400632900) (lf 1044926381270302758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 8560226107782356140102) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 188423) (lf 17114718399) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 1105992) (lf 2885984291) (lf 2885984291)) (node (lf 139650796044462) (lf 131953475846196) (lf 139650796044462) (lf 139650796044462)) (node (lf 999919527894007962) (lf 7010429357724455305228) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1695883) (lf 3260711) (lf 1695883) (lf 1695883)) (node (lf 128104984289447) (lf 117657945423896) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 1026940568519524424) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772459235) (lf 720660607338283034) (lf 15772459235) (lf 15772459235))) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 125354795368476) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 123159932829786) (lf 13893198023) (lf 13893198023)) (node (lf 57731139051561) (lf 936842186350690346) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85232590831888008332066826) (lf 3228023) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161703) (lf 112161729380396) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 1044949471014486096) (lf 65427317907527) (lf 65427317907527)) (lf 9372022478413690945710))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 17047142454) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 8560081960708442816524) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10805715085) (lf 3309873) (lf 10805715085) (lf 10805715085)) (node (lf 129204361732267) (lf 92369446043676) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 8043735291414593568844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15571132642) (lf 8191147090228696973344) (lf 15571132642) (lf 15571132642))) (node (node (lf 84023517546408279781031942) (lf 3211615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 8264979106917989695528) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901283135817486237712) (lf 131956428636256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 61030076604459) (lf 8781541988576371720240) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 33537051025429) (lf 756688309341978648) (lf 33537051025429) (lf 33537051025429)) (node (lf 3691421737) (lf 7822257255745224917044) (lf 3691421737) (lf 3691421737)) (node (lf 135804653068487) (lf 7010438362724686807048) (lf 135804653068487) (lf 135804653068487)) (lf 132507191877809)))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 810742500255236140) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 112162266251316) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 792708305771692040) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 112709673787525) (lf 3162391) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 6862891440528599253016) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 8486529196882861523002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530088654) (lf 7674611227969055965204) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 12013723795) (lf 3522881) (lf 12013723795) (lf 12013723795)) (node (lf 11068316686594672508964) (lf 8633913981795782049820) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 44535388872717) (lf 8634058127770183745620) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643239) (lf 936853181466918948) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1677893641) (lf 3457383) (lf 1677893641) (lf 1677893641)) (node (lf 12550840499) (lf 123156577386536) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 720657312494387220) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897071) (lf 1044943972181000260) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1409359877) (lf 16577650871) (lf 1409359877) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 12214255623) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094009373) (lf 8412724202890844700724) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 7969930263337716285448) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 253963) (lf 3490077) (lf 253963) (lf 253963)) (node (lf 57727112241161) (lf 963853888912949272) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 981901273039798344) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101272273) (lf 7305766419586253045782) (lf 15101272273) (lf 15101272273))) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 8265105201110486532124) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 119861129461846) (lf 6376005711) (lf 6376005711)) (node (lf 8781695141208057757862) (lf 8781505954281794551846) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 720660063086346376) (lf 3375473) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148162708) (lf 98967589650476) (lf 12148162708) (lf 12148162708)) (node (lf 102762974726248130400518164) (lf 972874284790382640) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203773485287) (lf 8781695123058330501190) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 1237127) (lf 140204310257855) (lf 1237127) (lf 1237127)) (node (lf 6644097059) (lf 13691314252) (lf 6644097059) (lf 6644097059)) (node (lf 516145) (lf 12214403126) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 7674512144379207122956) (lf 6241869853) (lf 6241869853))) (node (node (lf 927837190414745734) (lf 3195179) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 127555161366694) (lf 1144034162320818200) (lf 127555161366694) (lf 127555161366694)) (node (lf 57730333745161) (lf 139652607197256) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007363) (lf 7674701303260138422298) (lf 15504007363) (lf 15504007363))) (node (node (lf 7822230220957885309074) (lf 3539285) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 1144042958682406940) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 125358956118106) (lf 16040714439) (lf 16040714439)) (node (lf 13282160193960348811304) (lf 7969930282029413957674) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 1071978764957499486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 62129856716849))) (node (node (node (lf 756688309476966532) (lf 3178761) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 88253503491431971867082756) (lf 15033524320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 12482838586) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 7969849200743446724620) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 11879456905) (lf 3473717) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 94568469331996) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 116561923440716) (lf 120410282221763) (lf 120410282221763)) (node (lf 1900773) (lf 7674701306558673305632) (lf 1900773) (lf 1900773))) (node (node (lf 819738705199775878) (lf 3342687) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030833321) (lf 954855485617012776) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595533) (lf 131956697071716) (lf 132505178595533) (lf 132505178595533)) (node (lf 13355992209000575352874) (lf 936853181466968126) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 85837127663781805736280076) (lf 10200743943) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 434201) (lf 8633913994989921583156) (lf 434201) (lf 434201)) (node (lf 9076798002144061571270) (lf 7969669054559328321544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16174948529))))) (node (node (node (node (node (lf 286725) (lf 1007735) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 954848891969896476) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 954862082686779444) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 720650711733633032) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 352267) (lf 3326217) (lf 352267) (lf 352267)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 8634031091878768312378) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862875) (lf 693635711039127572) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7674638256168252833928) (lf 3440955) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913991695816810634) (lf 8043591149838238384156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 1144034165810479180) (lf 129207314800843) (lf 129207314800843)) (node (lf 65427989127239) (lf 891800691847757856) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 1080956277062434856) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1008921229322190992) (lf 131957099724906) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407411765419) (lf 7969885257028256448574) (lf 131407411765419) (lf 131407411765419)))) (node (node (node (lf 1335431) (lf 958517) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 837768496066019380) (lf 6375858207) (lf 6375858207)) (node (lf 102816283967642) (lf 8412670159695316156468) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622493337) (lf 7674701293364533772296) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 112710479093893) (lf 3326231) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 85772107743256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 126456320278586) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332287299617) (lf 8560262109091584475156) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 96768634470540) (lf 1026906483658915868) (lf 96768634470540) (lf 96768634470540)) (node (lf 12249052440094493409292) (lf 8855464092651374805076) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 135805324288167) (lf 936859778536783908) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5972893705) (lf 3391851) (lf 5972893705) (lf 5972893705)) (node (lf 12282388627) (lf 131952670539816) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 792721503602212896) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666798638) (lf 1044949469739221060) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 2483200005) (lf 1007677) (lf 2483200005) (lf 2483200005)) (node (lf 88521156264080) (lf 1053944576715079738) (lf 88521156264080) (lf 88521156264080)) (node (lf 11732412989545260630046) (lf 8634103146174271488052) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 647215) (lf 3277089) (lf 647215) (lf 647215)) (node (lf 7046766629) (lf 8265060162915189489688) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964745) (lf 14227767368) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859683) (lf 891795194289618966) (lf 1859683) (lf 1859683))) (node (node (lf 99516339658901) (lf 3457357) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 8412724189696705167388) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 8855473100950141190230) (lf 6375989319) (lf 6375989319)) (node (lf 62129454243941) (lf 8191291208715307974694) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 972865490711117960) (lf 3506545) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309031) (lf 8486340038001930223660) (lf 4228309031) (lf 4228309031)) (node (lf 14295908500) (lf 118755510911044) (lf 14295908500) (lf 14295908500)) (lf 140203773452495))) (node (node (node (lf 79790579942186610048679940) (lf 1974497) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235113123) (lf 1053958870097805396) (lf 15235113123) (lf 15235113123)) (node (lf 401441) (lf 117659958689846) (lf 401441) (lf 401441)) (node (lf 6241820701) (lf 693631312992616460) (lf 6241820701) (lf 6241820701))) (node (node (lf 2214731785) (lf 3375405) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 1144037460855750680) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 1080990361923141704) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731139264581) (lf 1044919782925172762) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 30238650343447) (lf 3277145) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 7895981175048344272936) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 131956025983066) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957033582820) (lf 7969849220534656024624) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 8043618171440365453450) (lf 3473789) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855784546461073558) (lf 126455380754476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804653084887) (lf 6272523563778688778248) (lf 135804653084887) (lf 135804653084887)) (lf 13577312605488242360368)))) (node (node (node (node (lf 548875) (lf 811059) (lf 548875) (lf 548875)) (node (lf 87971467575436) (lf 10470088732) (lf 87971467575436) (lf 87971467575436)) (node (lf 32439015923739) (lf 1053941275965325364) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603545) (lf 8560009900915381501960) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1400971) (lf 3162383) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 15704612970) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 117660227125306) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612375) (lf 7010483405318030360596) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5570224147) (lf 3244351) (lf 5570224147) (lf 5570224147)) (node (lf 26941055131685) (lf 98966515908636) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 125358016593996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61029808136231) (lf 7674737335355692335136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 18143619768329) (lf 3391845) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 112161460944936) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 666609718516678668) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 130857655943338) (lf 8191327250706466537534) (lf 130857655943338) (lf 130857655943338)))) (node (node (node (lf 1597579) (lf 7986667575) (lf 1597579) (lf 1597579)) (node (lf 18143888220177) (lf 1026919680147488820) (lf 18143888220177) (lf 18143888220177)) (node (lf 4094124077) (lf 116560312827956) (lf 4094124077) (lf 4094124077)) (node (lf 119311374647448) (lf 972852292208853000) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 7526974222789667537028) (lf 3277083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 17047175226) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 12986944727638820388896) (lf 7969714098252183502870) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 11812577420) (lf 8265060165114212745244) (lf 11812577420) (lf 11812577420)) (node (lf 114362968260748) (lf 1144040763417215060) (lf 114362968260748) (lf 114362968260748)) (node (lf 127008828350631) (lf 7674611237864660615206) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 88520954929289) (lf 3539307) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1071944680097038368) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735787) (lf 1071984262045827140) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 10000375941) (lf 17114783967) (lf 10000375941) (lf 10000375941)) (node (lf 123156108083344) (lf 117656804573256) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833775) (lf 8855491096656953032756) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060489244826) (lf 6124985642184786214924) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 57727649128457) (lf 8043735262827291246616) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 14362001480) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913024067) (lf 8560262110191096102934) (lf 6913024067) (lf 6913024067))) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 1144037461124186140) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 131955757547606) (lf 14027448519) (lf 14027448519)) (node (lf 62129454243881) (lf 7969849217236121141290) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 981879282807144492) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 999907976779907142) (lf 52232775720983) (lf 52232775720983)) (lf 8855513644349823500462))) (node (node (node (lf 79791760605869320014209030) (lf 3195139) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 126456051843126) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 7674566187574735667212) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 5436088337) (lf 3522861) (lf 5436088337) (lf 5436088337)) (node (lf 90068884532267569981440010) (lf 1144042958413971480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 16107044936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604255219359170596) (lf 7969759139746015428640) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695639569) (lf 98967321215016) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843385361) (lf 126458870415456) (lf 62127843385361) (lf 62127843385361)) (node (lf 131957033566376) (lf 1044931877553078320) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 18143888236557) (lf 9060286475) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 819754093060210740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631495) (lf 5903624711100845686792) (lf 122609976631495) (lf 122609976631495)) (lf 132507192074417)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 11274616843) (lf 2214846487) (lf 2214846487)) (node (lf 94905178115550791936065562) (lf 8043699249423435006004) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332425) (lf 6494019600652427411464) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 80999653353768227677749252) (lf 3293455) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338443943) (lf 2080903) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 8634085135074296856634) (lf 1630279) (lf 1630279)) (node (lf 1144037465621479638) (lf 7969714097152671875092) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 17047322700) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214755541699262988326) (lf 1044928579017981988) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 48929945346057) (lf 3539301) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691405347) (lf 117659019165736) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 76974068629516) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929895) (lf 8781695118660283990078) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 7158066364012550996100) (lf 17114783927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 12080021515) (lf 6509830173) (lf 6509830173)) (node (lf 499741) (lf 8412697181293080428596) (lf 499741) (lf 499741)) (node (lf 51133398212635) (lf 8560181037701221892104) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 253969) (lf 3391773) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 102264782405656) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453701) (lf 1026932871938015304) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321425) (lf 7674611229068567592982) (lf 15101321425) (lf 15101321425))) (node (node (lf 46732801122309) (lf 3162443) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228259887) (lf 8412670146501176623132) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1144046260975435860) (lf 1695823) (lf 1695823)) (node (lf 135805189808295) (lf 7305766428382346068006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557072917) (lf 8412526040109193527340) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 855780694075883568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 8191327255104513048646) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 319495) (lf 17114587327) (lf 319495) (lf 319495)) (node (lf 3422855203) (lf 1138760) (lf 3422855203) (lf 3422855203)) (node (lf 139650796011694) (lf 17047126068) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321755) (lf 666609715228344332) (lf 6510321755) (lf 6510321755))) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 1144031963297529880) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 1035947767908483144) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635))) (node (node (lf 117110136283269) (lf 3424597) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452263) (lf 1144039660147474460) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1144037465284935770) (lf 14966972619) (lf 14966972619)) (node (lf 62129453998121) (lf 1044928579018194986) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 85232590957989897410068490) (lf 3252619) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65425170161687) (lf 8412670155297269645356) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 1044953869060997208) (lf 52232641372183) (lf 52232641372183)) (lf 1974385))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 29140078338053) (lf 14630871130) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 918836583665827898) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 855760899578249228) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11879456909) (lf 3326257) (lf 11879456909) (lf 11879456909)) (node (lf 102815948431523) (lf 6641602571436743295004) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 8265096220299510841420) (lf 113813212455107) (lf 113813212455107)) (node (lf 15571132642) (lf 8560081971703559094304) (lf 15571132642) (lf 15571132642))) (node (node (lf 100615582834835) (lf 3277151) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 8633913988392851816488) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 17047486560) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 58830516477995) (lf 8560226095687728234544) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 18143888187405) (lf 810731504870522904) (lf 18143888187405) (lf 18143888187405)) (node (lf 450601) (lf 8043618184630142189620) (lf 450601) (lf 450601)) (node (lf 122609976533143) (lf 675614715459846152) (lf 122609976533143) (lf 122609976533143)) (lf 16175145169)))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 837764098019508268) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 1144026467618357300) (lf 102816351084699) (lf 102816351084699)) (node (lf 103971162662587912732344344) (lf 7305703361494888349704) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 95118293082253) (lf 3211543) (lf 95118293082253) (lf 95118293082253)) (node (lf 6715398561535624495238) (lf 7822122132363240767512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 8634103149472806371386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843297) (lf 7674755343157132083220) (lf 1843297) (lf 1843297))) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 11068316686594672508940) (lf 102265050841116) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132458639373) (lf 119860995244116) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805726957799) (lf 1044939574134423588) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5972893717) (lf 3228009) (lf 5972893717) (lf 5972893717)) (node (lf 12148170915) (lf 125355600674856) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 936830094608564244) (lf 14295916739) (lf 14295916739)) (node (lf 61030076833839) (lf 936859778536783940) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 2483101701) (lf 1007723) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 12214919222) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 8634085131775761973300) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 8191291192222633558024) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 385035) (lf 3522845) (lf 385035) (lf 385035)) (node (lf 3288670245) (lf 1008889885857742872) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852103) (lf 1008922871206674504) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709622460577) (lf 7674701301061115166742) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1144034166481567830) (lf 7449747535) (lf 7449747535)) (node (lf 9076843046387410583718) (lf 936839987327434790) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148162708) (lf 1144013272941756460) (lf 12148162708) (lf 12148162708)) (node (lf 119311307530389) (lf 1044931878828441648) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407411994831) (lf 8191291228506517274698) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 13691347020) (lf 11476983971) (lf 11476983971)) (node (lf 516129) (lf 7822338321638029361206) (lf 516129) (lf 516129)) (node (lf 6510321749) (lf 7969660049559096819724) (lf 6510321749) (lf 6510321749))) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 1044931881915957384) (lf 8412724187497681911832) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485877828) (lf 1035951066443415624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15504007331) (lf 7969849208440028119066) (lf 15504007331) (lf 15504007331))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 131951865233436) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 126458467762266) (lf 16040845519) (lf 16040845519)) (node (lf 132506789404901) (lf 8191291210914331230250) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 1144031964639707180) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 62129454063665))) (node (node (node (lf 756688309946753158) (lf 3211529) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 88255274378863047984037892) (lf 1035953267681312868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1017928978064261315) (lf 112162668904506) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 12913153249393488019486) (lf 8560145011103226118156) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14026940553) (lf 3522869) (lf 14026940553) (lf 14026940553)) (node (lf 129205167055019) (lf 6862999529118679597084) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 1144030867275546700) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892455) (lf 7969849211738563002400) (lf 1892455) (lf 1892455))) (node (node (lf 963853893275631750) (lf 3375457) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030833297) (lf 1008898681950765096) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 17047519332) (lf 123709085556881) (lf 123709085556881)) (node (lf 13355992207350703931434) (lf 972881979022803006) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 85837127663780156267462668) (lf 10201653272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 335897) (lf 8855274923874838855732) (lf 335897) (lf 335897)) (node (lf 8191327264458147414166) (lf 5903651732698609958920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1085498367650955440))))) (node (node (node (node (node (lf 548869) (lf 1007715) (lf 548869) (lf 548869)) (node (lf 88521223348365) (lf 1008892087498440732) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 963869282075738164) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 7305631303900850290696) (lf 1777753) (lf 1777753))) (node (node (lf 614411) (lf 3178765) (lf 614411) (lf 614411)) (node (lf 88859811084653856798556166) (lf 15435874315) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 8855392020763685584954) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 7305604288900155785236) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1204243) (lf 3473723) (lf 1204243) (lf 1204243)) (node (lf 8633913990596238000266) (lf 8264952078723155656732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 8412724216084984234060) (lf 129207314768067) (lf 129207314768067)) (node (lf 57731273252903) (lf 936836688792551456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328720) (lf 11274879016) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080978823360118928) (lf 17047568490) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 129207851638955) (lf 8560199081786545356862) (lf 129207851638955) (lf 129207851638955)))) (node (node (node (lf 1597575) (lf 2023543) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 98965106786356) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 8486457135990288580660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159866687700) (lf 7969849198544423469064) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 112711552835717) (lf 3162395) (lf 112711552835717) (lf 112711552835717)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 128655343566906) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600517712) (lf 5903651740395191353366) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46730922074131) (lf 3227975) (lf 46730922074131) (lf 46730922074131)) (node (lf 11812577450) (lf 1035913683047874588) (lf 11812577450) (lf 11812577450)) (node (lf 114912724082829) (lf 125358553464916) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 999913472794427428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 88520954929301) (lf 3441003) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 17047027752) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 936836691678330912) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143398363182) (lf 999917870841004100) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 4630814725) (lf 761917) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837687255184) (lf 12483354682) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105015911309487) (lf 125356405981236) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370723245044590002182) (lf 3178789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727112224777) (lf 8855355973274968883224) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 6913040483) (lf 936831191234412566) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108525703317) (lf 3490125) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 8486511165991677591580) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 57731273498697) (lf 8560081977201117233194) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 102266124582956) (lf 4228309015) (lf 4228309015)) (node (lf 14497259668) (lf 127551604064324) (lf 14497259668) (lf 14497259668)) (lf 140203773452463))) (node (node (node (lf 79791760533807327459983364) (lf 17047617760) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1017911383730471075) (lf 1080980467862077524) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1441185969645944864) (lf 119858981978166) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 6241755165) (lf 7305604284502109274124) (lf 6241755165) (lf 6241755165))) (node (node (lf 3288473609) (lf 3440941) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 15435874376) (lf 58829174317131) (lf 58829174317131)) (node (lf 55531981545509) (lf 6494001599448057430048) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 47830836387863) (lf 3359067) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583703085) (lf 8264916056523206393896) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 17047437402) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080992019110461608) (lf 8191210149419573297200) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 981886983751221386) (lf 3506557) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1107989974220161190) (lf 128654404042796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610110881943) (lf 6493884492663606050824) (lf 122610110881943) (lf 122610110881943)) (lf 1657386792259289136)))) (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 86321998758028) (lf 10470121500) (lf 86321998758028) (lf 86321998758028)) (node (lf 94905178124558541550665770) (lf 12080185396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 765686706262540296) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1663115) (lf 3211535) (lf 1663115) (lf 1663115)) (node (lf 100616656707747) (lf 139653681307754) (lf 100616656707747) (lf 100616656707747)) (node (lf 46734412128261) (lf 8634058113476532584506) (lf 46734412128261) (lf 46734412128261)) (node (lf 140202699612367) (lf 720657308803399700) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538393350187) (lf 1144013271868014620) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058123378647646346) (lf 126457528238156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65427854647335) (lf 8560262115688654241824) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214797335) (lf 3424613) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 8265096200508301541416) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 666609718919331852) (lf 1728595) (lf 1728595)) (node (lf 129207784521898) (lf 8560262132181328658494) (lf 129207784521898) (lf 129207784521898)))) (node (node (node (lf 1335443) (lf 1684411688424226870) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 1053941277911760948) (lf 2214830105) (lf 2214830105)) (node (lf 4094124061) (lf 1144030865664933940) (lf 4094124061) (lf 4094124061)) (node (lf 123159866687640) (lf 1044909887320522760) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 7527046280383705464964) (lf 3293467) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 954875276826345544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179345) (lf 7969741119849947774998) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 46731190542357) (lf 3408201) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 114362968260748) (lf 128657088397396) (lf 114362968260748) (lf 114362968260748)) (node (lf 135805726941383) (lf 8560054953404329705510) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 119307817394327) (lf 3162479) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187621) (lf 7822230229749414133804) (lf 3557187621) (lf 3557187621)) (node (lf 48933972254741) (lf 127551604064292) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090831) (lf 8560199086184591867974) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 81373256810629) (lf 17114783935) (lf 81373256810629) (lf 81373256810629)) (node (lf 1335331) (lf 126452897726536) (lf 1335331) (lf 1335331)) (node (lf 105015844192430) (lf 128654940913716) (lf 105015844192430) (lf 105015844192430)) (node (lf 122060489179290) (lf 6272559594774731063308) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 7046766601) (lf 116558433779736) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 139652338729032) (lf 57730333745221) (lf 57730333745221)) (node (lf 6913024035) (lf 6272613645666841002010) (lf 6913024035) (lf 6913024035))) (node (node (lf 99516339626117) (lf 3342673) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226795) (lf 8486529180390187106332) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 17047404630) (lf 14966989007) (lf 14966989007)) (node (lf 62129454227529) (lf 8560145027595900534826) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680279) (lf 1035922479140896812) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106488855) (lf 972891876573773904) (lf 48934106488855) (lf 48934106488855)) (lf 9372026984762365821102))) (node (node (node (lf 92918464454789) (lf 3227907) (lf 92918464454789) (lf 92918464454789)) (node (lf 29140078370853) (lf 14362435670) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 128655075131446) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034719) (lf 1044912086343516172) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 5436219409) (lf 3178801) (lf 5436219409) (lf 5436219409)) (node (lf 96218878664867) (lf 131951596797976) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291179273090748661770) (lf 2080840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604253569890156580) (lf 7010555469509138186272) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703057) (lf 819747495990444072) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 128657893703776) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925227) (lf 7674737344151785357360) (lf 1925227) (lf 1925227))) (node (node (lf 33537319477275) (lf 1138695) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 7969660047360073564168) (lf 122609976631447) (lf 122609976631447)) (lf 16175194321)))) (node (node (node (node (lf 1106053) (lf 2023603) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 11275427880) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 8265060178308352278580) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 7674611221371986198536) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 81000833945388945089052676) (lf 3326223) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875314855) (lf 2080907) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687899719) (lf 123157785346106) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144037465621479630) (lf 8191075026037589147668) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 33538393350181) (lf 8264979100320919928860) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 117661971955796) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777123) (lf 1044931877552914468) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5972893719) (lf 3359079) (lf 5972893719) (lf 5972893719)) (node (lf 3691405331) (lf 119858042454056) (lf 3691405331) (lf 3691405331)) (node (lf 5839151123) (lf 792710508083281932) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929839) (lf 936857579513495620) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1089541) (lf 16577781975) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 12080734260) (lf 6509830169) (lf 6509830169)) (node (lf 4094074925) (lf 8634058110177997701172) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 385041) (lf 3440925) (lf 385041) (lf 385041)) (node (lf 2751782921) (lf 1144016570134511640) (lf 2751782921) (lf 2751782921)) (node (lf 48933166964805) (lf 1080976068271767624) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025113761) (lf 7010555464011580047382) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 8634031075386093895708) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 17047388244) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394310) (lf 7969849215037097885734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 119307280490633) (lf 3309935) (lf 119307280490633) (lf 119307280490633)) (node (lf 93091568025196665124454420) (lf 8633886968994110799916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 936845487368699952) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203907735759) (lf 8560262136579375169606) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 581639) (lf 140204310388959) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 17046757448) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196298414) (lf 8264979114614571089974) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869909) (lf 7305577262904345001996) (lf 6241869909) (lf 6241869909))) (node (node (lf 1695879) (lf 3326247) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 8486484142194890063896) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933703852041) (lf 1080983764853276744) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789603) (lf 7674638252865355120666) (lf 15369789603) (lf 15369789603))) (node (node (lf 6641530511650192507012) (lf 3473749) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 126454307012636) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 8486529214475047567450) (lf 16040714443) (lf 16040714443)) (node (lf 108807456308923179341512744) (lf 7674737340853250474026) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 116559775957036) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 1071975466825269336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 62129856913489))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528894341157) (lf 1053965467167572064) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 954865381221662778) (lf 15235342531) (lf 15235342531)) (node (lf 52232909938719) (lf 7453340366678639755276) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14026940557) (lf 3375413) (lf 14026940557) (lf 14026940557)) (node (lf 129204227498147) (lf 6862963500321660567580) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 8412670172889455689804) (lf 120410416455883) (lf 120410416455883)) (node (lf 15571132642) (lf 855771894694527008) (lf 15571132642) (lf 15571132642))) (node (node (lf 118209782161559) (lf 3293535) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 102265856147496) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298454544) (lf 126459138850916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13355992209000575549514) (lf 891817184522174526) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 33537319477269) (lf 83571943997464) (lf 33537319477269) (lf 33537319477269)) (node (lf 450585) (lf 8264979113515059462196) (lf 450585) (lf 450585)) (node (lf 135804653068439) (lf 7305586267904576503816) (lf 135804653068439) (lf 135804653068439)) (lf 16175145137)))) (node (node (node (node (lf 1597573) (lf 135255098540210) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 963864887586111532) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454634) (lf 7896161325630509187124) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509781) (lf 7674638242969750470664) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112710479126669) (lf 3227927) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486285992611741450374) (lf 8043483061248158040088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8855464078357723643962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018385) (lf 7969930269934786052116) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 12013756563) (lf 3195205) (lf 12013756563) (lf 12013756563)) (node (lf 11068316684945203691532) (lf 918820090991411228) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12249052440094493458500) (lf 123159530176596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407277777095) (lf 114354578554916) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797321) (lf 3309929) (lf 2214797321) (lf 2214797321)) (node (lf 12148170899) (lf 8855473075661373751336) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 999880489391865876) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666995278) (lf 1044946171204288580) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 4630585349) (lf 1007707) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 12214255627) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341815) (lf 123157382692916) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 8560226073697495678984) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 385031) (lf 3178785) (lf 385031) (lf 385031)) (node (lf 26940786647049) (lf 1080947480969412632) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 1026937269984591944) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101272225) (lf 7969849206241004863510) (lf 15101272225) (lf 15101272225))) (node (node (lf 117108525670547) (lf 3375437) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 8265123215508996046876) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266164902) (lf 1044926379994939430) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 972865490711134356) (lf 3441009) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1482900) (lf 100067101294636) (lf 1482900) (lf 1482900)) (node (lf 14497259730) (lf 972881980969123902) (lf 14497259730) (lf 14497259730)) (node (lf 131407411994799) (lf 8560262142076933308496) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1630343) (lf 1148553160883421374) (lf 1630343) (lf 1630343)) (node (lf 12013854883) (lf 1008922873824018516) (lf 12013854883) (lf 12013854883)) (node (lf 4228259873) (lf 112162400469046) (lf 4228259873) (lf 4228259873)) (node (lf 6510321741) (lf 8191020978444014092300) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140957193) (lf 3260715) (lf 1140957193) (lf 1140957193)) (node (lf 127554691580040) (lf 8486511163792654336024) (lf 127554691580040) (lf 127554691580040)) (node (lf 99135754527527676485877768) (lf 1053965465221333064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772442819) (lf 8560145018799807512602) (lf 15772442819) (lf 15772442819))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 17046929436) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1144040763819868250) (lf 1712209) (lf 1712209)) (node (lf 128108608659625) (lf 8781587021274110623786) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 837755303000948874) (lf 3391869) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 135802505322663) (lf 119858310889516) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 5682227753418909384712) (lf 119311441748167) (lf 119311441748167)) (lf 1657386792662138960))) (node (node (node (lf 1138699) (lf 3227913) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 8265096210403906191418) (lf 55530236715075) (lf 55530236715075)) (node (lf 12913148743045081579550) (lf 1044912086343778316) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11879587985) (lf 3277113) (lf 11879587985) (lf 11879587985)) (node (lf 129205167022243) (lf 810733699665920028) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 117661435084876) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273482311) (lf 8191210140623480274976) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7896026202252887867526) (lf 3408225) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030800529) (lf 1026913080728682536) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 128658296356966) (lf 132505178579089) (lf 132505178579089)) (node (lf 109412288176132714901618730) (lf 1044939574134472766) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 85837127663781805736230924) (lf 10201686040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1405152774043533336) (lf 102266661453876) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 9076798002144061571222) (lf 720650709586149384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 974965))))))
set_option maxRecDepth 524288 in
private def p47066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c83dc54f01b5026683d8098913f0b5c03c489180a2031c028888d112227644ea887b113e0194894816aa25b1f6c2b9512b8d661802894c2a707820a72893c08521914496491887a90e7014404388732205448e4548924a24311bc43850a3a146031a88fc33920fd44763338fea9abf040c88d4cdb9abe125c66d493793b624da88dc08d068a036a286c08f0a19446602880c7111a276443d8069000a43e288bc37d01b5429606390a502d9249e063888d112227644ea887b124e019c003849aa22b0f7422b4511811e1442889cfff0aed444602e834701b5442e10e80832215443e34e8576a21b0f44847510b82160f44864510980720262883c69d0cf9440e29b805108de440a882c0512207130424e50ffa1fe031a880c9490ae5421e84380c6a1ff224443f8068912f225c06350fd80a206340b648718ee613ca1eac05110e10f3e1ea83cf1fd543ee44680c6a1f3420c14350f78326423a876d0ed018d27264f089c9102143d63fc8388a1e70144156803d00c943c60c680e505660ccc84750ef8d4615da857c7d50711423e02890af12f22354142800f000a423a857c0511106228c85750a3a1460a2a876c893121f26d44875093802a031c849886c91c325e447050eb80b6179c0be492193aa2482496c913125943a63f68388a1cf25e4457507ba0f6031a447c88f018d425620580c7212a0742445c87f11150ba620582e8a1cb19542ca866b0c79438e1a48452a1c30214174490393c2240a86fc347053925a64f08968a1bb429c46e4895912a031a4a9c9e112a5436e14983e692030a5c1f3487990f22402103c0f3040d43662c98feaa1af06b403d50d58aa2036a869c55d0d2d233607888cca1a30bac46dc0c72126236a46cc9d911b1433e3578600a19b095c386828ca197275446848c3918621fe4ea887ea193014c06390a502e5431e07780c6a18b27ac48050c382021af412648f191b623c41b8488993b62222477c8ef06e13fae40888491fd6271a844c8112112262a85bc08500aa095c85b82eb119e43064ed88daa147428c46850bf80aa42da83dc88d13b2221a466c089009202aa43ac0490096083a439c92d018e21d444b486b919a2354435887310f624ac83d50bd9122031a438c0c7111a2244435887110f6249c83dd07b00d142ee4ea8926a17323544bc892aa16f095c14350b588de175425150b3832641f2813c04b204d42c602980e70592064c063888d112221ac438887b113e42be032800302d523c64ed88f0a15b023c855c54b01b542a685280c6a143428406350a793aa227a852c89f2147275444850a19126408c0b548f390e623ca83dc0070939081e044820720f5226e4ec889aa13f014c01e80e5031a41f603280c720fa21ea456c9b51159422e84588cca13b086c0b5509b80b201da84cc9d9119901d602c80749153276c454492393b2248a84bc0c7212b22a4849c9db111d22fe43588bf0475421e843889483c7022c0f15091822205ea450c8a1136a234a847c16b00ca423644d908b93b221ea844c9eb138d42060469080a027023c8094045876a011413d5087850a421643988d4934b27844d2508391aa031c4398894a1030d3c18241e78116079a83fc2570509079e08c81e691df031c477907d93b2223283dc04d015501ee02c807a93831f8443bc877138141e62af8528a0ef022c0f350758ab21a6a839c25f04c2207a838c17707d541be04f8532a0db07340fc506b828a419a834c829092e175a833c3990775416e22980d90d31245642486ab20b6277a43cc8791229419635488230b2226044aa85b4a0c70514830c39b0775417e353905d92a6416e4f0897ea0b3051c10550578b32188482ac1470b81414e1cd814d0775414630784971f71272e4e58810916f22dc4aac9d712a9259e4b389eb1165413e08f881ea09b25bc4c38908a0972544824c9eb12cd411e07f8380a08b18f4821c81112d6275c4e5504192a225764f5895ca07f108421183a7060523e64eb88f8a07b027c120820ca07709941a88302a07320b430881690bb540de1a78300a06b0d34181458d89fe14a22c1c583019e1632819c8230c1616442d950318bea17b40914ffd88e63ff2817c08f0aa611cc288502d8222055a815c371119a27644774247819e091a814c05f095a20dc255502780b203e40d98076a04b24a4811c9b511414086256901f8e321c8c40f501d87360ee280dc0d301ae00d280cc8210de2405e424898f13ae278a2fec8370bfa017c2a984aca02b017c2a984aaa0271554288500b80b2040480550118aba036a807c813103217fa2bac5370ae9403607c8059201706e403b5009836a18c24b8c9d912e1401e065824aa00b1adc801c54f0b15400607f83869fff248c4ec89489ffb023c2a985088c07180c40a85fc9ff715342c54ff98d6e153c34b4ff780b215342564ff580b203f403b4ff38a9a12aa7f8c659107e13a47f7c63b1fdb21244b38feb93d627727f4c35106093f9e12e8300931b27844c64fe586363f8e42488e9138627927f0c81d102a0a5c1f54fdf907e196427486409fbb1ccc7e74fdb8caa18f27ecc1170242082a7ebc12103c13f562ce859f00693f4e1b387e69fa321041c9843f0852103a7e7c25d069a0a927e6c655107e19ac2ca863a9f97197c28f4fc986ce0c6a7e3c5670ad634227e2c49709b9) (q (ReplayFast.packedGroup 6 0x46de8458286a36b25d433e51b3856e447a8d8c54d095946be2cc85bea1bb437417643ed87da0bb28d6c25121e6422c14251ab8ab612b28d4c399077143d608190f4a34f42648cd51a5910a253c2bb51a3803201e28d0c6d30de5467e3d6878ca33b0d2c3f68384a3370f1488f519980b6036a8aad1550aed465e4328388a32b18cc0ea5193881608740e8519188a6463e22a918d874210928c5c349225146260ac8161022a0ee28c3c7d10f9e461636c878ea3071a942b8518181f6426a8bfc7af01b545f643b8898a28f016c8a3517b8dfa12b2460c889118145e600d909aa2ef0a1c009849ca2db15748b6517587820a2a8b9c3330e061f643d1501186ae40428b7c55922dd45c6450828aa2df17d425848c3918608ea8b6c85d22bd45ae1c8840e8ed31f543b451698bea12aa8b3c54d0b0945964c3889710f624b40348007093540ae19987030fb240ac1435163850e235c4d08758a2c317540b95101930e44028afc3570fa145761e0844ea2b7172437e84b2a2b3217434d515790fe01a21f6c3ed11b9455634e824ca2a711ac24e5151822205ea8a7c91b109145361ab91338ab6036a478c33111e20baa890c35710a6114a885d0cb1299442642e835708a944161e590fda23e228484e50fb92c6271a87cc89b213943c60788078a1df100422750cda11a019285bc065211a427285ac35710a61152851c9dd130a1a9a84fc94713b90fb6865911e87cb0f9440b83ec912342e424e467580ba224204cc2250ce902060408098a043015487c4fdb80aa428a7e5c05f204121ce29f887290d7015c4354fc9842a427a2fec5fd0bfd234602a88d085d3021417449eb8a7643ba438c08710e127a6043912093cf152433f49e5867e442a4f1c057219927862a090b493bf03fc1254187842a061a44fc05f113d276e02f913293b3085487e49d7842a43c24eac5392209274e040910893970ce485b406980a201a2032c05100c901ae028806a80cf0144033406d80a201b23bfc83d0efd1dee41e877a8efb20f43be4779907a1de23bbc83d0eed18fe41f863e8c7720fc31d46ef90421bba0e8c08303a10a1602a828485d7021417541d38106074a0eac08303a9127e02b849e893b015c24e409581020252277c08709dd126e02b849a8947015c25144a180ae1282144c05505110a3602a828c850f0154143428b80aa0a2a0b9c05302e505b6029816c82df014c0b7417180a605c20b5c05302d513b604384ec89e3021c27840978102025a4e1c5691f950ede41283b68b6f208c2db45bb904616ea2dcc8230b7116d641185b485db021417644f3810e13ca207c841081d190641f86408c7b20fc31e49b9907e3f6a20ac8410829104e42084128823210420845b3904616ca4dbc4331f911bc641086f08dd7208437546ed90421bb24dac9d7139526664eb899892c3275c4b0493193ae24c24c7c9d7131d26be4f089d2928327844a048b593c222d2417c9d5105d00564ea8014933b27544ce498793b243ea434c9d910d124d64ec89ae923b276449a410f923a043a48dc91d1235242e48e890a91fb247447e48ed923a23b245ec91d117926164c3898492df261c4b74963930e258a4acc98712b1251e4c389469267261c49948bb930e22ea4d4c9c31351266e4e1899a928b270c4a2499193862642437c9eb10dd268e4f589a2932f27ac4cb4913922626e24d0c913134125ee489897a929f244c4a7497992f226da4cfc979133d232e4bc88ca92eb26d44ba4965936a259247fc9b511fd23164da88c490db276c436491f93b6247a464c9db119121264f4884893bb279c42449d393be21224e8c9dd1091273e4f28848939b278c424482f93a620ba408c9d11021271e4e7881091332734408486f938e2042087c899021d0056437801490db21b400a486990d2005288fc055223d427608580532139437e02e90dea1cb20fc872503b811a40ea81ac08d206940de04690369fe7017c7f94ffb81fa3fea802c1012009142604785088167022405940af811202ba7eec05d1fb90a7602e829c8a17023c285450f811e143a152c05d05490a8602e82a0853f017414f42a380ba0a8a184c08d06110c060468300860702341814305811a0c127f3c08d1fcd0c1e0468306895b017c256417b80b605ea0c0c05b0301060e02d818280fb016403e40ad811202b2055c089015502c604480b082ff016c0bf417d80b605f27ebc08b1fad078604581e083bf022c0ef41e581160792257c05f095d12c602f84b08957017c255501588e640527e7c05d1f9d452e4308698a2930124078909aa28f0d5c86a509180b6069c84851458dbe00d28a1c23f10cd23a64e188e8a2831b4c3c7513f80b606b40bd407780b606b407c8076a1db008c01884ac8ceb19d40b988a31222111233ac67521da111289ec6bd0b1543de35982488967017c259507f856641fa873c6970d32431e2d08650922325e4488507f81ce43da46ad0e711a924f61e5908e91a30cfc10e840b20fe111446889d5121922fe489893c914f2764453488d81d6021c86386a5117e22320c3c109030e05aa89dc08b225144e63508c6880f3016403c5137872210ac7f55135835218027f4c1750245236e46d82ec8c7302347f446358c7218d47f548938ab21d02063c893018d431e29b90c6a267040c898c54d01b544be2c88feaa253) (ReplayFast.packedGroup 6 0x11ec2855359939e26a43bb49f9935225b24f8c9f113f204cc4fa5357a6ae280c0988a04a6af04bc0968a28a6ab016c0be802901b54d4e02e829f0056036a822c65b107e0e4c0e69044a6a316649a7c83b103d4d36244934b8d921baa9a4c17710764d1e2d0864b24ea18129a2c65d0c2a1d3c244925e8b5b202c2d686eea68713fc2985341928e264a99fc9cf128a149299ec83b0bf54cee27c852ea67314cc35d85bea66f0e7c0a083bca66b197c84f89c2a6671e543658776a66302a4194532f83fe22dc2dc5185811e02348c2532d824a0efa995c98f137d4ca6044808d065546de8db8068a64f19a4355532590561b2c7f553238d8e20847f55321811e022c327531f8ad2428a98ed2ab0d514c6e3b082a4938f271c98cc9590b654c5e2da8959138d4c560a683bea627051c10748fb932223ea988c125041d4c3e30f924ca61b25e444a530b909222f40fe53098d921bb2342c08f01161a1432753078e861bd2982c4e90eed4c0e30b93018b2616d27a5c08f01164baa759c2e709d23acc7a54f2b908249a2759ceb307a23caa975c59b0ca100e601c80649b434c049758a490052060c068844f1b42290238bc717103d36865078da10cb64bbc53a4da1941e10bc1c9808f011636844858411039a431c53a4da1885e4bbc53a81cd011636844208848a603292421f8a40a5ff273c43b87dea5fb26a448352fb8e9e29524e0c9c1139d4be64e789910dd54bde4d48778948710fc52151e98a7e47a2911d2230ef14b7e420842d25bd4bd64e788770fc54bce047808b0b421a34329519f811e02348cf52f190824b7a76ec58b0a5d39ee76e8efd03da39ea977c08f0116431a976c089011608fc10652eb8112022c9749091041d4ba6044808b04194b9e044808b041d48be91789cca5cb49a42d952e3931a26bc40386eca5c30d3412e829e972342340b54b8997222e242438b7aa5bf0b9c4e890c5081d4b761318265103d4b6e40f826508494b66042833111294b5e3598698a5ab040c2c4486980aa094443452d38a8611bc38684a2a5a31c342504ef78216429276ccef703da3b62967d27d0a214b360438541130d4b2e156825104f53e9e0a483be9e171a7c33e4e778a2a146c73b4f099e121a7c3528f0a9e133e9c3518f08a59303d419180aea58f106c0ef52c581fe036a961c55b09614b063fc854d0b0d4ade02d92b6a57f168491852bd8d921bba95dd2a701b6022c21252b98a2e145472a51dba3b6126a0cace5d032a391295bc05f0c054ad608080f31cb5479629c84c123ca128274cc333066e3a62959c77323854ac626084a0a55f1ccc15252ad8436042c0e852ab930a2772954c7730f494a9e046834f01b54a963c5902ea54704240858e46a14b014c85252a18db620e440f529f819e033442e87cea53b0cc4129830d05d54a6e2a3870109394a6606c80cf252f0a7c94ac01d00f14a4e08c8182a523178c947c559096149d62a99274a15308548548170a51b106c1a7844ea517106c81b438b85ca107a1c1c38b019a0e0a944c0a904214a1e21a8b14a0cb211c30490649d5f0f1c75752858d8e1bb2941c5910c1216d2940c997131549fe0a283baa4fb168432641618226077a0adc1610036056a93dc8491216104a93cc34f08a949de2cd85bea4eb11cc2565273931e269a938c0a9065949be1b3856b0e9e49b64e788770fcd49ae40d86f8a4d325644ee52678caa1aa2932c59b0b81259e4b391f8a4c713fc8e452618736109292fc953131a1bac40585b2a4bb166c2e2525b815249660ed820e8ef727444d1877aa4af05dc92ac83b0c09494e1cc9246a4a320ec1f4524f939e26a43be524d8b321702925c1db249313fc3285247907605dc1f452458736490e17c8424a48319a4326490592aa241291fc6d30f1148f627f864aa47722ec4ee5239806a48de36b86f2a46b25fc3535233907605dc31085fea463076c326522f92aa16d2916c34f08a548ae48f894aa45305442e252278dae1b5401a52258da61be2911c9a313a148862cd864aa22f0dd488b51f98cae47e23dcc7b901b5487e12080daa43b054c1de521b86ce0c7290cc13303f9485e27f84f70f99485620a9213a18a22ca908c2f90f15483690689d0a41f27441c8920da18a1052905c2f9083d48261cd841ea40f0e4420a520582a60efa901c85b0841480621a91ff846a07ea8fec54f0b02036a8fdc6c90ef947e62c98640a3ef20cc42f51f580aa24ac85d9085217a002c14351f3810e150c4c351f1811203cc06d51ef8e26266e4cd8898a3db102c22251eb8a6614328f4c46f098e479e24e91e5a24a01a28f1c10120f5061e02985d513c240940b940418082014c07091e3030e226c44351e383ea02528f0c03f01ce0b342698068a3bf1b643c451dd807e12ec24e91dba24a019a8ecc0490159475e1a587f30aa21f328eac119227d1a2e34591d38b42192a8e8c11903bd473e1e3816aa39b0e041c387ed05bd230604a88c10475472e08f839b03bd47262d086810c95471e0bd81830bce07128e2c1df03c6048432551c3861a094c47851c190f601a2843c08300aa0cfc10e908687db0ce412b840b07a20fb28dad1b511a545162e4867c8e5f1b848a247298e521cbc40f51bf86920e1a8dec47708ea207a8ddc92d09354256042833b2129236e042833b0816236a8dcd0c105d9))) (q (ReplayFast.packedGroup 6 0x3a48f254038c4246ba0c3c223030d47b619d91eca0570ad4815507f866641fa439c0e910e54ebe2af9402a0db10bc83653a5898e4e929d6d3ad275d4c0e32b9302a6cf087c9b352cb807a4b2a968c54725a14b0608192c0a86f0d2496251cf8442473a174c33b05d127ae07689ea93d314fc4f449e7844a279a4f1c33d13c5278602b89e0a7db14dc9f6543583724f8aa19c74525094abe1aa92aea5071974941489f81f6227a4e9c0df13a54f5e38d93d6a1e30124878503b8f0640ea7f3c34d1fcd50c6a0c9427015d50be3b084aca85b4974286542b8a1a142c019847924620c1aa14c1af048d509e00e801f284b0c0c06c850aa8471c34435542190161902a0fc1db0c9d50760ed941b8c9a20742125419819a033c18180330a154e0e2ae91e786a2036a7f1c5690d4d07ee42488bd03f53d7e13b831e9ebb076c9f84f5ba092190218ecfe306393d5e1d083e69e5b26f43f047498e9209c49424eeb868e0a8a493c927000200348ed4eb58796503274dd1e7051128e640d873c8077035c51c803a9c2f039c4354a5788d600fc15b83cb281e21ec4919099093a03141454a4d8516422c0324a3980be3d5c02c8e1709763d4a01dc05d1e5a016c75a803b13ef0f2c51c403b80b63ad402c8e170076064c4fb403b949a0f0402f8f5700ba3cb402d8eb500b2385c0c28f5b07ca00ec0da8eeb01ca08549c1908f0baa0d047ae8f5f10ba295a01dc18500be3d5c02e8f2d00b63ad402c8e171d3606ec084803b00d621ec44d909902d605bc9dd80c10b923d7414592d70e1a21747af4f5b80ba3cb402c82b71c2d293602f8f5700ba016c75a8f5b0b9e293441d8601282f20741f5541587361082a09c0f7016150462ab83510f0a1f32435d1e710d5503e0c9806aa81b09441558284a817157442e869691c7095c47154099066168434685faa50f1a3493e4def88524a1a6f4c48d2579066e21c843b177506260cd8dfb031237ba566c8291b052a76566865b153906760cd8197033a37a2a03c10301fe1b0a9fec74f27f950163a7874b1aed500e26093b8a8032e1c3a68ce6a7ff338c9fec75517394fee3a2874f19cd41d62f69074a7f31bc499587e08c8b048432253f7818a030c14293f5914205c29f9c251067e0a128ecc0f123b14fc62cd864c8103038c29e8080a0db196c83653ef8dba00d29f6c46d0a2a13b29f5c42508ad4fa638f91aaa06b097481a53e7867e0f147ed53e5a5ba207c3c38308a7c703e403e53e1833e039403253df808e132c3748492a7bb15543238696a7b71b7c27e8788a32f03fc8cb824c8f97023c02d83e307b641cc40f847b00691f263e480d90f954f6617c8326a7af204c40c82d320e64f561a3829ea7a718343088d1ea71303ec9c453d188620e3c7f553758e1a4dd2101c20301594f3e32b85930b654f364a9897f0d594e061289380a797233c14252aba5561ab29e4c6af0c661a4a9e3c64703c14f1610a80eb21494f0e87088e125b14f0681284a2a77f17244ec53bd844e1ab29ddc2230baa05b29dcd3b9099a134c7d953b99f2e13647cd53b790760fba95bd2b714d938263188ef70c5d381e7028e09096a381a6fcc4b51bf14e9625f93a4a76b0f444eb48c3831a230c03253b385ce3f429d8c4c3099e38a29d7d3af1f32136c7cd53af89a2134c7db53ad8976131c2628fa8a757095c81050bf867242fa8d6c2ad23594ea671a84b71c5d4e4e00884a2a7030aa49c0537b83b64dea980c83527253c1632b930084b73c142608f0684b3096c12c886ea74f24a485d9023217a00240b653a5897238aa9d1c6d10de94e8640c88130c014e7e11a8a0ca73b1db43b5939b8da21be29ccc937119d1cfe36386ea8e771cfc409873aa72f392476ac2151c8939ae00684a29ccf399c76a81f11cd5399e0fa81eb1ccd4e5644d816a9def16642e24dfd89fe1e226f6c0a90a6537ae38687a69bc3086c77b4ddf9bbe37b46ee81ed1bd5377e6ef8de103e237f26efc1f503d6377a9abc2770de1479e009800523cd47762c890688333016c02c81989dd316442d94ee788d64772741c05f00b616643004df1832e37c20ccc19b1d0606640c78de89d07016c0cd80591be206246f6419b833e066c0c98e829c1b0a3445081729c03076c1054dff80ba01646ff8ee91c1937fe02e80591dce38041578dfe9dcf0aec1668ee693e34d5c4f8539380ba016c22483a107dd4e4693583b8a71f017402d839907d527ce4f983fd07f628424f9c9f507f227ca87dc82921f641a29c6c59120d21a9c4ae897ca71724ac4cf8758a7130b5c03e5387803a0a729c2c8811252130424d800700cd4e0e0c9806d211a05c29c0c333204124f60c9893c90d721ac143537f90322074133537d86124dee1d08420a6f311ac25b849aa6ef09449bac341050d4dce2b89157a2ae25329b8c92112714dbe80d84ac9deb1b643c84ee99dea0acc774536d8f7a1b6439b511586a644529b5c0cf019a21743e946458c8a41da9b4d07305394d9e31b81d4a6cb08941a18444a6c7086c0858172a6c3168c9afc47b103d4c360d3817c9397191c7fe48e386720a32345c11d0be2060a1b6c22102e50da627b868a86c7021c3b9825706c6408414389cb11ae0da448987a286c70d8c17588e32182244c447836d0f450d8e1b28363261a1e8a9aec3fd07f62db29adc5570f02) (q (ReplayFast.packedGroup 6 0x1dfc37a89a70e862664602920f892e1c42547c1fd13ea193440c84e3151e493c90786f928830b945ad543f8f2a4c92907ca2d05ca138c37c8823241d493e4fa864d1032205417284e3249e1be421888231b3e20f499288490f26242c42f843d22d63282927c9f5145a138c326881905ca1be44118f2b9b3e311a751c48920652a3e0fe927d13ea2a3c6c34d9b89561d02665c609026608d49e69282987b0c2406a8034951f313c43184311a9235bc547813316b12a3e41192831e56329a4fac64d0b52207440c858f24fa0b9421089f5151e218c6cd4b5b88622094a1c4a8f85ea0b94218943f104a138c5478d310df23a8a547d43f09f6023c2718a8f0df220946cf8c3d16b6332c0998b54999720f4934928296b7367c6a14a8f951e00d46b880a7087a2d6c0998235199616d44ad891b249e119a665c6150c12332aa1fc4310892138ca1d86f9104a367ca1ec3f118d550ee1f88c6e9b3710c441284e30df250e46c34c0187d611524fac64d10320b94600419982be00d402c819913e9300664c930b09c6313c6cf8c00993310d45864c018df2311a0fec2e5038e07f44318c99180220942188d9b19593006516930b1d26138c1728c0118a1326627b8863011e2a54530ca6101423262a1ccd9f1af92c3e21a8b0ea7cb2d740998d32a1530284854530b904630b2600c8491e12242c40684151801493e1ad832c9933326429950a986fa0cb261ecd9f1ad52b462188ad0987730ec5838c3d10421b2421a8f0895a335a44128d9e833b067455e860b15a13c1e02990a883fb07f47834f09907a493a783cf0909ee29dc7838532a56f240c7e85273846a4aaa90acd9f1a4d483e6cf8c48944f21244e7890b1352289a784c53309ee023c64c80cb1e0f162c3fd832c93eb06ec4fa4ea39b3e34a274fd2730dd93a3630a8b289d1718546714dff8c2a33a26d3c4311b3d36763038609256d32665308c9582060cb2645c309068a0cb2642cd9b194d2c062188435160130966128c2913e720846cf49f193e6016c02c81bd13e237fa640c74f2699313621a8b0a981b2c2c6268c0d046a15ac6d392aa988308d40fc4bf38ad649b2501c431086a280a54cc23715312d3612e834d06112d2609982351d16116c7464b17826608d474a4b158036077a53bc0cd061200bc0ef4a09941206245674a678226057a531c6150c123332505c79520a128260ce8ace93e706ec31548b38c2e06220fec649038e13dc27d82e5011e138c0488527014e028451489f3140e29840fe86f91036204c9f2835110be31045a68d210872486445990c5240e32620feca0b104a298c41281fd14122c6c58b4a0b97ee30ec5838c07141630f2531ca651b3631fa0fecb49192a10e40fe4a6185e2036a503ca771456281c52f8a09907a3a824f9c08f1452024432481c705ca28244f98a610df2206c40993e506a2217c6178a6519160e4420a8909117647fc59c4a61838e0b942718a11104a2994531883d1b3a299459a8a611901299621584391629298e2188c85166e29861c8921523fd28a61a792c70046036a508cc2516022fcc6148c0714172084364842f249d27ce0e382e5011e138c0ee82f502be00d45328a05145210e44128d9f14c21bec37c86d114c6092c4f991ff14ce22e44d49332941302443248a090df61be440d88130da2282c50891d127ca0d3c1a8816110be092c5f688670ec601e49a38627037606246ff8133154937fe74a8e9f0d463a8a508c6fb0df21b441328813011e077420d815f006a092c4f9941110be219a4f9c05b00b21d8c0dd89f29417099436281c705ca023c2718a33006a077460388231bfe1df44d48a2d139d28264118091038e0b942718a1114120774089824b0862282a58dc42b1b3528260af8a0903bd282e5058d9b16362c646cfc83d1b3b1b249274d9b9082483a505c1331d42367c6ce86a31b35282641181c705ca023c27182f101b6092c505883d1d4228243648431249d282e5058133046a366c75041fd82660e4490a81fc9d43208c21c813326152bf61a887ce9423208c0488649038e2844017802303ba4a9c1848c0706a22bf45168849117a3a5e8ff8b0e9bff2c2c11a8dfe97db181c5f6869f0d4a3c242d78e9697db2fb47d186a11e0d2bf68fb885f106220d457e4dff980e2c2c75081fa944f1df440686c9082a2fe2508c091011e4b1c5138a111bfe3a4c41181c705ca023c2719439006a0bd451689d1134631443be86c9188d50e65018235086a07ea6ffd1f710be20c441a8a33006a0bd457eca2d15f9301e420883d17f52bf64118bff189e30c45f78c4b1082301a517c609186128b621a842915f92846191824b06a2208c0478a2f0f9e1f4c3f48a11006a4b7441b8a2d0c4e3c22508c05900ba280c16e82351bfe2842517c79305ca023c271884b25ba00d45018a2f086a4c9641e877a944f023ca1c81df05e2289c06d4ea197f610bc5854e93907a3142603c3930b224c925f6c5af1d421a847494aff8c2e2aba516c3511046289c01a92dd05ea209c42587d3106e20e4624848917da2bfc5f88c0d180e0e4c420842f0d9244ba513ca2d0912289aa1cc3231ed6092c9638f7b08be3c1a461c0e511854cbe332932ea6e703a49b948c181c2230284ac21d2129236e10e88da94af12ec52b538581d24e1249ec2b712793c2e29d8f0aa3cb) (ReplayFast.packedGroup 6 0x2fec692520787f62bc2692c1a7209a0b942718d2516b5355e2c889b49a4b0bc417284e31aae24248258d250efa1b24a1e4da7904a369c6bd504b904a481a6b8c59301524a241068125038e16d482591f896a3203c3204027804e2d420d3d04d28ee358c698883f104a02a481784e3034e35c421889d1209247e40e3820d047e51f61fd8aea834f02a42c9883f104a10c44e689d112aa41248fc8fcd038e352c107820d024a4c0c2da8aed0c0e069c301547b8b7616cc1da85aca8ef355c484943a944f07f40c4904d05ca289c43089f509c62d6aa34c8651ad1481e6d38d5aa09b41345fdcded0a962fea692c0a9011e138c4d5896f23f2071c6f6854b0a22009c692504d85ca138c6278c39185a35662c980a9188e1b243be89a7135625544b791f9038e083c09285b90912303a6abc2f10152023c2ab94110a2220c4013847908f637b4692841d103d3496106810101b5327e4308c54993708f40ae4c07838e083a5a8c0d70a21289e0548ded1e56152c5134909889251f20c4c189121228462188a2c921307f40c482e509c6284460394771aae24245af883d2842073465649099aae2094a368b4d205e0b942718b51121251e45ae93250f2a2d5a484c83d104a2424a1093251e1207343ca86c5186a3292484ccab039a481c484896f23f234ca5a8c8251b3e20f45a89421264a3c243ca86c5186a326c0e68b4e96a334945a8904d193d355e6b3882528da2d3481782e509c651a46cf8d59264a3c243ca86c5186a355aa3bc189142251dca3d8b58a8fb20d442f547b85ca138c65381cd240e24244b791f91a5d51e641886d10e8151de0fe8d60980f209417284e3180e2184a3b8d9f1a52301c430947709c60b944128d9f1ab62d5427182e5104a367c8268ca0a8ef21846988d6105ca2d642718ca7209b07348fc904d240d51d62dc947392b2264aa36c55706a2259aa10d4211002200c3be89f90c8150864e88f0920925082508c1fd0312301c5084c3590621d02603cb4901b22fee2888bf988f61be25a4c3091617099437c4a278a2211ec3794a1185ca138c5088823180e27448248b0b1b3e289c5fc8c35039a2c22585cbfb186e2c2c0e691f892cf0c240198510831307f40c48967169251c4a364b05886a2c12a38cc5508722d7aa37c6230bf551b6a36818903fa259c5a4882505ca138ca338d86a8db06240fe896716923152a35c3e928bf04640f04b49a8be10c427182e51692517ca34c82528cf3c2436286f8a8cb0fc463854638202162aa2fcb4905ea0bc481782e509c64c2c64c8f09264a1b143658793189620c439b874110be1d7c224829c9693313c5a4945f28c3204c37c545f90be155ca0885110da211e440f945d874250ea5a4c4492875259e0fe82e509c6259c5a45101891233a260fc5570f9d2b4630385fa92cf218c17a82f1205e0b94271910112ce2b44a2e8b01183d5176a2e8431104a367c5a9545d904a10e46cf8133107a27347848955101616d494186070c2e35043018ae702ee50f24b3cd2f08622d646b781331ac250ec224937d038e259c620545b838e3102880c4e3220151669b08510a8af071c2105455846a07faa29d23b03fd5146363874525f1513e2b592aaa89b26944de87dea8971b2c784419d82060e220c4c1fd03120672a24c0350752511e2d2881e8313155c27a857b019e035c0c483230a6543c62c991f9209616ca0c4c2f505e240bc04784e30ffa2184432824b0a66029c01a94470df21d743b18819102643c462a818908aa510c3138d371aea298c6b38d8319de51246a741898752108453381190c0a189c0c45449892e19ac7da544785ca2d26a1c8b48a88716940bc9254833b0674a21544592de3f32a21c1fd0a22009c178808f065a028406d5439904a361c218943896934c2c5a48c50a49f0fc46325101a616313c5a4ca6516192826077910091670fe45d1419d86461fec2994189831206ec5044189837622cc0ce818915c522ce0dd88b316922a92795c7f50a6537be824897c9a6b1fd43794a65886a3caa4fac8611b0d07f627b81fd14ca27d464380a9065a446c2be853293eb02a44fa832c9937367c9928c9f0f2a326a4fac4f7015229946f7864903b2321c4fa834522360c2407f80fb003a4a2469a815ca29f20946d38ca09a6b219c69a92dca153218c62a4def841a0cb464380ff223534d641a88332526189c0e14d2d8856481a642c825194e10ac6424c87804a03541844c838b1637b2532c0a909ee023c0ed925b257e08343268117261a205440e842114ca01741f58c7f946630ae1f88a3c95fb10c4547d14f08cd2996a1b832c93eb02a427b808f0efe27d2505c143049927d66458025222e0cb23bfc0a905e2076c92d92bf041a193408b930d102a2074854842110c24a9c02e8c0083fb07f4326927d102a20644fa8a8f249e1dfc6178a651a62209427b8afd169a13ec17284e309561d0469a93250f2a34b23bfd27d0c9a205440c89f5249e2d3427b84fb05ca138c6f7877f104a34bc43184ab14161d043c993249417189c41e882505ca504442f843d1a2e282c8b5890b1091282e6418c8718fe282c63b477f9bde2d3427b84fb05ca138c6148c2b0956510c3a08c270f2a1dfaa21c2e509c61e4c9859324a49f0b942718def10c230bc69886f9183f209490a477f983e309c36588291422)))) (q (q (ReplayFast.packedGroup 6 0x2094a258d2a984f4c2ca258c26961f2fb45058b0f189e34445ac813326b14cf692a933d02ee18c29acc8651ade08d46ff8ce9090a15949e685baa46b0b8c8ec832c961f32545f69235161d49a61fc8b8ca46b208c1728a0b09c61d7491a8b570862512a91ac439287d463e0e3927c8ebb1b443ae4b0f992a2fb450582e509c62c3c411944b1e12312c362875d8eba1bd2825c5a903ba193274bc091065932564308c94988b3114a258c429b3b49a42dd4c95992a138c6ce4e939ad218246a04d9d85ca50e26b8c565255535661d092a0992b138c5f682e514163032641c4730aa6142a626c81d084130366238c9913e6313a505c1db0c9a506c2d4847905ea142c43280cf2036028c1078a0b04192fb60c4941d002d299e1f88c6294bf0fe45cd4a0787e22c42502c3f118cd27c65b683f517dd192619387f70df506660f0918e802f21940c48017084610941d0886108aa0dd419340178312005c0e381e10752107c430843d1a6e062462a81991ade0cac048883d1d422d2a0ccc18918aa10c4193835b06f60cac048819903f70fe45794199846a47fc3248466802f0624a0d81c709ee023c4328199002e07ec52f8b1483f72c044128d2f107a27c4502832b046a02440fd49f1811e2c52324c8b5122d005e0c4941b10c2219432481c7181a005c02d805f01aa401c533832b0122149c5038bed189a107c22a92551b3a27c2626d41b002e299c02f805b0c92205c30289f11877149c3fd832893e3401c02d805913e13036047818909ee2c525f8c83d0d9228ae80b86ec83332184587808f031213dc0cc8a2b162b445c19341998312506c0ee84fb011e2c54012801700b6401c0cc4b158312023c27b941b10c24c2c0e391170652024474b8e9324752c1688b8035014e0ca2581c83d0d924d6256ec54b0b7e16742cd851094cb329c5ac81cd1ac128a6419881e93eb152c2c54967819a033c4b3424783fa218417284e3048e27d2513c235045e2b72123cb5b145107f60fe8247004e48d417a80a9144e023c7ea85c5028e4ce431781fd048e009c91a82f5015237b42a58511011e3f5499c89ab0b160404106841d26c220cc4334a27811e289a4d5c08f004e0bc46f6854b0afe036a123c2e509c6091c4d588630df21b146c3947118aa209478449ab83fa0bd41238027246a299417a808f1faa16fc31782f5011e3f544d585c494cb023c01392351faa17142df902f0c42356408894610c0926ae09d8b14848f0b942718c4d17e2313412382f503fa0b942718c0d0c0e26ac412883d277a412c3648d6916a6350421882350cd64c724d5ca03187629946cf91fb086a2c144d59445160530360478c0c989b31344318d86989b27d40fe8c95189a313c6b788250c0e320a64ac2f5011e07f4606c027246a289e7ea85be848f289c17a808f03fa009c91a8fd505e20b9427185bf0c0e188430f8d591ae200c41d485110a96091c64a8833103e1b1460693bda77a2094a33c4311e114ef65018c991e113036a3e8c0ca46b007c0538fe98a22152c2994d7183fa0bc451388611ae216fc64a8027246a0ea421084550c5e04ec7f4523585ea0bc404780350c5e13d42e281b5036e48d2532ca0314ca2c2291ac0db222e02842bf8104992b188464a8d589ae3007c05385110af614ca6acc1570b89325681783a9288611542104a2785ea07f4013808f144e3f5464a4bf190c651c45f84d258862326264ac1fd0b8a321608981e099072d646b08ce91b0a08d441f944e981b31345018c0d187531362188c4c987b078406780310a212fc64f98d7c962b2fe401a4a27803607824bec74f19d107f6047859b09f613dc32681fd190e25f405481d92452289c61e4a7d886210a45f84a2d8c0e16fa501c821188d25f62cd864d1406166c32681fd011e2c544be84fb05ca138c61e82650df250e42718c51145328b44f98c4692fb166c32681fd09ee023c4be886310c228a418480cd190528a60548c87144f0bbc19680db020637b24bec59b0c9a07f40e384f709f6023c53b8b1514522184431824b12fa280e08985c492fb218c5a682e5011e138c61e826525ba40a437c8833106a20c4425897d104a35c4642497d97fe2c346078c3f189630c45f78235092e10fc77c41fd89ee023c27181db14c22a54065805d00b20b94430886303fa162c29983230df60b649ce41fd83fa280c02f805d15163c249928d9f0d8a1b2c3c98c3514f907f64128a32834f028464a8532831307f40c480a9034e289c91a9077041e08349de823f12fa34bc6168d3728da2d3481782e509c620946448d1d1a6635c421594791ab125f6054923520ee083c10693bd047e34944be8866a87f208ca3353bd82ba0cb400e8345061148d601780310612485606c8510a29f25a491a497da8da208c5a6902f05ca138c4be914f1ae1356641e932513a21e5482490c5194a35b47e6916b1ab2351a8a7c0a9065a0d145a4504d9f9a35326d3c3f9174935c66d3914f08564c947848d9f0f2a1b1461a8d7692fb51b443182e509c635846538d6f1b0a41344be8ce91bfe15ac9de8d70a09b10ac82490c51f9a45ac6a48d59887a47da692c8231a4a3154a368b4d205e0b94271947917fe313c6298c4b085250fa692c2e509c6313c6ac8c3897f70fe45d341a7831207f451381a71a4a413441282e509c610c45fd92149a4b) (q (ReplayFast.packedGroup 6 0xfc451e9116960b280c5198c3f19322c344248b05074e50fa530ca611629512e00b886110ca166c32681c71eba327ca25945ba8b62cbc32f8b4aa8b7199c3308d08a897166ca259471140e20f4412843113ba22ec62081250b82181c9398d150aca33baa25c83d0862209442484e307422d6c1728d75287e2d7aa1cc6070b812cce9928302802f218400b4b319662195432d8b32966334643308b309a6b152c288847b1a69005e00b8d36a8630e84213542b811e036427a803508aa0ea420f542786f60cb200bc861002d509698c934aa83712249a69319a632264aa0cc593277b164469d4af5886a10cc57a4b3f8cca2cfa9afc6570cc630527d1c5651f454d6609885b4a64b1b5c37c46e58dca3faa00bc0171b0d4c362468b2a9d43185424485b2967f195c32e8b3e802f219400b4c9b95f631145a9415fa322108a00bc15f1d42005c64d4d31838e0b942124c9b97f214443ae80d9107a208c04784e3193631546b38d8308621b2c4ee8f0912de0b946984017907a057c64d8c55002e34546778d671aea121430a84310313164c5954017802e0624972c0a906552c2614b8b08a31f10dc13b89cd131e4af48c6c48919dd311621b8c449d43057c75043b187623faa750c4e318aa359c64d883d104610c45ad82e513a241241f891f918e6071c8c64d9f88662772698d1f9038e464481f4d0187f22e5a67bc6570cc619746804c9b8cae19746aa4c4584ee2fc2612c3a118230784212419983c206642114c0d91d225144d483210a421ddc1ad855f0f261ff2600c2e523f52fb64cf892a97b34ef44c94bd5803a437a0afc86102bd2ebe1c7882b10dd2e262af92aa82bf057c69b419b846e4aaa0afc15f166e066c5af4b3783b6193459ac8190df1066e432819a935b0e843bfc83907d5066e62a877f033635d44d6861519dd26b611a81331b0e1994411883d1092277445e895903f226b42da415f90ca057a595c82325c9057e0af8d86934f0244190415f934e057c82584f70efe35f459581db283a193440e8421069e0c0c00e802516164a9a595cb0d15f609dc218883d10462d2c32e89cf13224af42448b289617027c1068c9b041d269e4d38d869603168457cc83b02ee17fa4d3c77f02be315421c86651046138c5808af91b3e0b9441e84391046199442488bd139a263c47c8133134e09dc95e83b709120e3c62d4b018872199441184f7011e138c57c8d9f05ca20f421c88230cca212445e89cd131e0e84099941b134e107c0e38277088e3a8495e8091091214cc2bf8a5301b52be60998439107a199441188651ad227344248955117a4a0c620918f1a812ab61bf837701b5147681a8f568a0308d41178aac82bf21840af941d0a02147459c850102be4d6428ed41d17d914060af941d0a3a2ce428e8d2f0a3a057c3bf883d185e33f45ec80930872209442488bd10ca506c2808d208a3b057ca0e851d16bd282e246882313ba27346cf8947131e148c18a8de88a3b14746c3477b88f24d7a28ec15f0efe147441e8d150ef62faa4d6c58f038e19324d3c8652836516c5f0477ba836024ca1c451d8efe20f44118bbd087627744a384e3183a024c2918485182114060e391fe82bf1dfc27182e51602282c0af877b26b230b4280851d166d14065809427286240d404785008a3b211c57c8b2b166a09dc8fd89a7135a263c47692bd0a3a0c7a3bdc15f0cc619744328d088a0350ac0ed92bf041a0364280901b0c9a083c81f8263102a4c34600415f8efe2c04505815f0ef630b46978825206a0b9464184e317ae10cc585477b82be1dfc5808a0b171234c4412903505ca320c271877a9713138c3bf82e51602282c0af8bae8ef720f421c89f319ee2f54049944b0ef621244ee8d230f2623b44a3873b063e148c3b0826f17112ebe5d7843b18492ed64c78de8961320e47ab415f8efe2c045059431206a0b9464184e302be208c58484311b0e2c2e6cf8f09264a2d4c36286cb0f26076c5858d769613313c4118b0908662ed45d68af5091a47ec0ed820f134e193409289550b1e16e2584d3251e12367c3c986c5161231140ed8b0b8e822054326415f8efe2c04a1381e902be282c17284e31616361c606843505ca138c4118d9f28d1303611a869d09c60b9421a88231b3e04cc0f494312832092c7248be301263432585c1e918192c0601780312849282ea138bf90a162c2c80d477f90c22c043bf941b03b6219450594811a3d282e32e866528d91dfe50584f716021dfca3c947f2903198459c547fa8f22194690547994162c0427b865d0cca1dfca364b2d965a51e4595865f166551e6330866719e92cb6331865d0cca2cb2505ca0b160251de5f68b3926b3199c67d4bed8cc619945974b0f94ce30b2580d3591a5e2fb45059359167220f45f68a0b26b22c3c5808c2d104a2124a3b88651a3d51dea1f83a114cd23ee47d83b6a6b321849ac547187e231a2a36c86516954d664329359161e511452fca5f187d4d666c38b0f17da282c9ac944503f62c329accb0f26b151161bd8326a6b320f44118435046a31540998849117a4d640ff543f917a246c11a8435084a107c0e3843d23fe119c048835b065150e60e38ea0a79b03dc05653bd92b216ea9acc0910655325630a8ce6961f21845874c2787e2317a587cbed192a2c3c1728a0b0eba34bc58084e3184e) (ReplayFast.packedGroup 6 0x5226105820f01e6093298fc36717cd427e41f883d1ac13fc62b584e9294d3fa61fc8b709ae33fa42984d0581ee162a28ec3a1089220d420f8d050606147496e4d0588920e8420f8d4b01b20d444848d050d2635562f385be9a0b16646824d4b8742112441a948907dd341640e841f16660364349451d903a2054224851c999f0e844848449106a107c81d881e955727448248fde8bcb2aac2cd8f5d03b619442aa86990b7e1794576926b29092f7632f931e95db0e9c36b881e959720945308d731a122f8467084e9086e159c84f851e955735d46aa8d051ace20946b886070b7e171c2cc814715da2b2c21b8bdd0c222aaa565c6070b7e16642c78acb15aa186c6674acb8cd618447f88aca95db352c3088aeca95310dc5f54d71907e20942188d151b0e274427490491f9a353c82b8af1046e35c46774d559aaa528443354a78cd6453c7e6419b8c36066a7dec5651f79529641c82970da21d7c39c54a38c0e171aa50c5290fea1bea480c8391201527e3a186faa93b15442c5549b838e0b94a1054998b1e16faa4ac73d0e72524e2ad84aa9aab35542aa86969aab0eb46aa548b966a16fa620c6f910323102a43c1c70c8124661d0851c91cf0d9c4738919136e0c841728091083e0844988c43d044e119a6b1c83f1ac50c7e41289cd139e23e447483b7063e02449885483844e082aa20c3a10892108290ac2e51eb70e84224841e831320fc0c44d958742112441a851c8a4315a404985209aab057c4334d35a6ae4cac7e94d318126365264cc277203125ae2eb896112d531062e2881b0dae11eca4285110226152ca4381e0982301340554c0d82f618124d5c1470b8d0dde3308c4082bf21840af8d86848f0ddc16c41fd890e3e8a0ccc43704ee32620afc86510c2315412381fd14c2143c23d84790a1a005c27189ab0332171437c944101b20cac102815e96b70fec56c4a6194c22d4632c86551a1129866a9865f1a05066612381fd0a1a143c01880d909c652440cc82e516b6091c0fe8bf90a1d203647c880d076d26ae12381fd002e26ac28784790b8a051c5fc850d019e40fc6be801f015e093410681c7107a209421889d12092273468a8beb04ee298440783fb1fbe2b624d5c24703fa143ca488bf909c635f44128d1517d630345af41fd90c2315443081fd16a2091c4d58dec96a307f400b8825048e10c45a88d35103a163c271903f182234c44f9451d8a3a107a69ac81d0b1e091c81f84e31afa485421281c7182320f44e88f5b1acd2d462188825107a2d446088d7d1a6a27346aa949714c135561c78c729a6b281432a9470982334d46aa83a718212d462188825107a138c1d09483182235f481f89cd13a227cc82482e517d6109413b81c714c22d446b3503f9ace19546ba4c3d907230ee36e881e982348542e28533040a1092324cd5b0caa35a20fec017048e20f4a488649187a07f461d8c110b8a14cc0928091086252444128849117a524a61ed49109c610c44f982e5187a16742cf948b0a2130f6a488431104a20f44e89049292a023c27185bf0b8a2814a388fcd293214cc02680ab019a30f422a903ea933152c2888031003e055c3108d4ea92b138ca48843113e60b94a4a549784ee2faaa4acc250b8947fe02680f5015519261239491002e47fc0fe8c110b8a3094324943ca9272d7ca2a8d74a923523c6a9865b1695523e32a8661168547fe12391ff1af9523660b86591865522e06c8198a91340d420f546d90322054a3649ab935630ea612c3a1184a044c2124bb388662ecaa43c533040a1712a42c42508420d3c18154838a962b74288847908f617149a8942b828e18ba6aac0271a6a2fe490a8d550a6614441d080a52855355669a8bf9242a14cc2888425014a075c80d4d059aaa195432f8d049aab342c32c8d54982320742cf8c10a42b2fe490a8b32a8ff0e849a8546d85321d02a1fc4d5099e130c7cb52399036107a8ffcd3517f214cc28880d9019e2ccc055801b033132664e68a6191f229841db4c0d887220f44e786c9188a024c13b87431819091e00b859b0c9a071c7ae824710ca50fc64f886116be21844128439193235d264dc09323fd091e64f8017048e48e47ae843128da166c2e28865104a049432681c7107a326c91d8c40a473166c2e284fb20963d74047947f0cc228341fc83fb154a48e457954818ec61beaa3fc59b0b8a219427d904b011e29e41fc83fb17362b8c91cc763029648e2a3cc3b50641091e00b8f5d048e51b64308b5ea87f2194a2d4247848e21943308c9b90c235d2123c0171eba091c2cd864d287e10c4412883d09c6512c432946d16962bec59482771936273458187430e8e1d4c4c7879316ae2bcc1f892bd1622133c26582970b7e4aac39d8237202a1884552546d8b3619344328431038e51b45f085bf19c220942718b03188a1e4c3a187470ea60fc46b68b9b18d20a5c39d90150bd626b2a36c825193320f464c546987e22efaa25c8611af950fe0e38af510ca2c145868a03107a30fc64cc9dd046a22ec53081f8962b20dc40f4a61824a1712123c0171eba023ca2584f7048e2c543308a0d14c12c5627b8865011e29e45304b05987e19845864247a89613dc27d801710ca412c7ae883d011e091c582808f287e32645068b14a87f023c53c8b14993310c4412883d011e2124a1f83270742))) (q (q (ReplayFast.packedGroup 6 0xc7e13b838f063d26d61c7882d1369355e1c7882d1aad54760e3820aaa37263c4c04e9f8cd6175a5dec4311779282e2748a0a862f15a4955430f8d921f8418783171d3e5452295c4e306ce10cc410884911da0c8404889b70ee614ac81c551981225422a8bc74f27f13fb632a8fed21c954563648778a5b74b6ca42551383b648c4a65d4cb0ca1544641e90172695543e4768994aa1b13eca57550b82860294107550988660d9c18e5507a6561f9aa82c489031114ae2af852aa5ef273c36492f691cf263c47355038d9620ac3ca82830e255406872896f1b3d53fea7e94cd290a1094210801d004a00bc1a792dd01b6166c58554fd8d1e13dc32754fb80be44caa7cc5b928e64d2aa7bc74725094bae0e390e4a1e3076c9754bb5976a27325d5c43117553006274848d279e43c44ab81c71352300421254f5891a5282a79c38f0b2a53c64168feaa9cb208462254a9a37a12caa4dc82117e15236a3986f0a76f17fc30085590d2d30be00e802f185d4d7e2b3851e82bb082c106804d02b94bd641685daa5ab033c34c4d9f907a367a93cc61b1989005e80e8016a29f4b5408180d9070d41e62d18a28a0bf138c83c503986ce10cc97a4d638caa453c31d450d8aaa14324e0c367138133de824863c99e708dc98e4c51829e0ef261bc5bb186704941dd4c2f82ba53ba610c4850aca185482f93ce982f16543359038982b121459547e38ad21f8a5fcc42524f210824ddc3670fc1265e18a85228a3b1c4c17dc9971375005e00b82fb0a392cde41e8d8685f7076c59b82fb103a19445fc8c138aaa142a17dc2fb08493026092820a975b20f44d74b3382624c0a565c1771a95179667b8cf28a3b005c2f2851d29be2b2c60a8c1b181e30b461c8c4f0b2613a46104acba9be305ca468c091866308a2f2c5e5002e2ccc5d68cf71596304c21b8bdf17ce2f4c5e88c298b2613a430a8c21890a15942d9851f183b25144ab4c13975a33dc5028c2718260fc4a734c13831212145dcc3f118b52b2e68c8d0919c235bc242886115952eb628e8a669667147469b8cf71aea52a46b1882513ba25645998cd91a06185424285650b764aac99f8125044e02441084b339a2a33bc30a84850311179600b93b70a3a537c9858c1d28823d6c0e38861166619a42f2949b18724d7c61b859313722eb44b7897f13ba1a9c6018bb88bcb304c6028c21185217946114c1d8a3a4edc00b8c2f26162ef49af8c3713ba25bc61c8c1d038e539260ed1f9183a13a4628549ba6be305c6048c33986612145d98188985f147461753b7802e1474a4d909f14c220949db94411eb6071c21889dd12de2614a788b330cd226e46818cd90aca185435349b98b2626e2599c90906a22ccaa78cd0929c2354c7ef8d6ea76f1474a4d8a61104a0e842188d7529e240d49db82fba90a0bec59954ef8416083c07980aea76f427c4ee896f12b20e840e3841b29de340c66c8565090a066c8198ad91a7605dc9db54f1904a427c4ee896f074210940e38d6729df47e468a84e91b0d526e84f8a611a3a34bc5eb8cfb086e13a46a8cd372882526c7ad4d19907e20f46a84cf58bde207a679ccf50cbe19546794cf599ea196468c4caf995e197c65e4d63907a358aa75c68d257d005e00b94e5a9ca1be2a60c75f0de952ee21884331775346ea758f2a804f20fc41e8d1a802f076ca76801710c23b740139325298252eaa76c01f014a35c2a75c6170c323382a74c3a7083d539e634861518b5539640d86d72909538e32e86571aa5005e00b8866a9c3354c2c98d1ea9bf303c61f86151859537660783fb15813fa61f88fe89e572b8c5608615159d37be1fc8aa6802f005c37d8f2b0fea0224052852917f237bc9358424802f14740ed80170d2e4f742a78528a9b721549358420a9b3153c27b8528a997155434c4edd8112023c06480d31db952862c88b2a8043022c01094be94c7532c53194a0a1e3195c87854d7a95e107aa6ac02504ce0bec06d53d3a996298c56793d31a2d532ea658d1ea9a7195468e54d184164a4c0df54cf89561ceaa66c08b00565212837c10120dd2ede32a8bb6a99733843058d3e804f032c01354c18daa1be2a50cd170c1e3312013c0d7004e162c2944def9666035417d94ba802f005ca504c038ad215ac6014bb7a1ca19ac8a745e589d215946f7451da986530428e859b1eba1a34a15451da982179428e8bb720ae53225dbc5e5176e310630385c7028e30fc6188611155d2edea6088610bca2edc6208c3e9fe31b2c3ca8778988330546278c39181e314c60d8ff1186130de41f883d186d2edea60851d10c22edc6208ef7027e415c41985990a5214c404f858b0d22153460654c9955e0fdc5f74bab88662eaa6f7c6550d4e37bc31f54c7934e14caa15c5bf28561712a62c74b1895530e1cd921c9f7b13a47de54c18bca2edc2cc85c502a631525dec43317792ee62198bb8976f2edc317948a976f051c5d8cb350b892eb64b489af08662edc5d68fdf1761305632f8655182952fe2108423011a52baa5ec08b011a108a974c0c9049a4ba2a5dd4af006a52e60eb9484a96f51040eb817d1a9552d6067869295972b2c6a954af874e0ea401a45e58bca52bc2cd81db0b8a051ca2094aca967051ca5654af8bca2cd42e28147295d52c68178c0ca95f1474a56c3f107f62ac2a55c56b1fa5) (ReplayFast.packedGroup 6 0x3f7a00bc31f002e35a400b831f004e35e20aec1db0b422c2a013c017063e35f400b831f186e311c01383a12879009e18f801717c630dc0ae86491ab6311c01383c91a82415c5f894ac879320f421b882513a2412487283c928ad057600b831f02ba311a61bc39b186d0c7e620831f073633cc61f4c41a31e3104a2e831ea31f310418f839b189d143628694b0833320840cc4d198e9e303a620c0271882415c18f83a1295a0c7c0138c4120ae0e841cd94c898833104679c31f103a009c1d094b30b893106013883d063e0e6c40b881d104228dc5dd8a331a3210cc61c8f5d03b6544c32886690d1e53fca168c1b028e197c6208cf3155d3fb66b9874f19c12aae41e8659155537a640c859d292935561fd8ae29a9720dc40f8c098db64fba18fc31f181251c46ca8d74999f30f401a4b0ba5b620ec5854c09863e30dc61f4bf9aa3a43925f8c5991a9635546674b0b83b62fe218fc027063e415c61b8bf110762c2c48c8449240d2c2e5858c5497e3009c18f9057186e2816a5694c8863f281418f8c3717e2195441f80271812071c5f884310caa20fc41089d1209243946ca8d4e981310c44109441084a2fac172884911da0fec7af8af101224c4a5f8c6551042313c5dd8c311b3e25bc87281c72882315218fca05186e34645f881c7063d2fc632a863310420fc4a80431f986e281468c84310caa20fc410842505ca0c7c3648bf104ee2efca798bda863f10c45f3831f18dd2fc668c8655107e1b24218882113a22fc44d1877928d2208442488ed18120c6c3ec94829a33195441f8821177610cc62a886118a649bc6074a05804e281468c90571fd9346668c81db1b2a359a502cc37231e009ca5690571bd228128c7c02718aa463c61c4d19804e510468c8d66a31f076c9438d189fdb009c7f6859910764b6c48c81db0892359a7f6c027296e359c6f4c1db1a312d6e5ad8c389a3310842cd8f5d2a26216c96d4c37a43a009a31fd0490c7d282e2198bde804f009c00b8d7d004e35d40138beb14164074013865d10422cdc62a918f1b0d302662a8c73086e0c7a599cc5507e231ca565c83b20e1282e69b8027804e005c693801717c6407462384371af220f46b4865d104627744ac896f02ba356c5998ae7287a2b2ca2092eb1a810f26224943c82bb076ca20943c804f0574a7580271a3220cc68f8d5329c2538c1e48d6f0d922f844108c09187e2f84364882128e251045058f5a981350549048a0b838e0b942198d9f13a225bc4d1863d18121de21e4c02708920f2447bd471187d0f26013844918d20e6c1fb927f15c5009e0ae8027203a1974a758821213e0f245dd8bdf086227344aa8b3315522b2ca3443c99fda0574a75909f004e407432e8821297210cc4e6898f12aa23dc1e489a704ee2ccc1f892bd0912316c5658ac0934f218462948f7989e2ccc1f88aeb159631ba1e4c82129d6427c219865d139e23a42c9883314160f2413b89b705ca3d6c47b8c26879310cc32e86c906ce20842c983c9078624645f743c986ce1974410843313ba25bc4e788e9139a25544d789bd0b26089c6f485b5134e049461b8fd2878726bc48b846707860f247f548f7904210cc4ee896f11ee14ac3c9863b0cd247daa5cd4eb203a20cc48c8d569fdb40742248fed28d22eea7f6c15d004e407422494eb087a3fb4a41c861278550ee3a38c0ea78751946294feda13e355c7f6943b189d3fb62c9865d104210cc1b38d9f135e273c4ac896f122e23a423382271bd216d44d3812524da30de10586a3186d37a6113865d1b3e25bc2c986a10d4a26e431d9039038e1dcca8c820c934f16d42d981250dd2269c1084c27984e306a6abca051871354682489b8986f071c4dc4313891a30da187c821061e26bc4e88bf1137a268c3f0830d2a290c3e18789bd131a269498483132a293026334879310bd2ece19893c28b6303bc3ed833711dd009e0ae94eb004e2f5c6978d1d0b6230b421b86551042273c47483f118c63d6c6a882e509c613a47af8cfb012214c22d8c8330b622c2e22489188b63318c1cd927f2a49057680e815d1766347c6b78be11a7e30fc13b85b11b2a31a22d8c5910d9220f4410838f105a16c49e8415d9fda40740ae8b0b181218241f88d9518c930265858d951042197484f843113ba256450285930b6a04941f8909f18ca540433581c729064c72585d09f0cba20845dd8c31187228bc62784331b3e19ac4ac896f263a26e49418227038e30220aecfed203a076ca2094b9287640747f694b90862076ca20865d104220f436489cd131e057413b8bdb1aae2efa0aec1db28823fb480e8de907e2317c5208a3d1616057440e950b0ca152e60ed94410cba20845dd8bef186228bc6278433105a164441e86c916563fac246838d1616306a5dac821107a2ed27f6d01d1fd905760ed8b0b07525484837815c9617076ca7e94cd29721094a429035003a099458594d49fdb208468b8bd71a5e30b4219883d2a52071c0ed8fed1a3954a6a208a66aa4f1654335856909d2358aa80cc6f177e3194a808c66aa4b0fdc567550d891a122465b54ff83b6166ca7f865124525432505c83d141523de41e88210a562c0a2d8c6c9107a20842c8886f131623dc95e85b1076d52e601794b8976710c45d95523814a0842a85c1db09f6542ca575521849a0572a8fc98f2865)) (q (ReplayFast.packedGroup 6 0xa3c133558b915221f2ac4c731103d561e2c985b8996706dc1704caf995e19743318cb2ab0b20e439e5535a95e54d2ac1c59b0b3e41daac0d2e7028e4ba2a9acfd52a6a00d2abfc03503ae52faabec5a308f955ee1d08acaa95b0cac196837506110ff65fd94ad174e41ac1fe8af0a4d349a460d556b9a0230e209ec211041a04f4ab5557987324a82abbc2e706352ea62148ba8aaeb1a0493e5573892e353a654c841107a32a2a53c655294d324e41f8841192555c62ce85c4aadf1eac3c5556d83b60832ab5c08b006955567f39554aad30fd45df5567811602342125565aaca347c32f8cfaaacb19743318d089a43050c0274d0b8aca197c9554cfd99fa34843318d0aaac741dc1065561aa024d3aaafc54f0d31557632e86acaab705141265559819203441c055578daa1bcaaaac73b296240524f8c1d913e14d3e2d0934ea99f52c4a675553868a0d2c3c55551868a0c027c9cf011f161a8c7c9554f823205ea585cd3b16163522aa5cd372a9635d2aa6c16d0012261a084c10902d9552e6c38cef1a2a30a46b3516b885645aaaa4c34f06115496a928bbaaa8f1dcc175554588f21422aa1c5c52a8320741dd553f82fa0faa7efc81d10363f7a985c825261554f61ab87d2aa7715642565521aa422faaa9cccad087e31ca7b7c4fb0a513dae63383f5172d387e70f8f6b09763dbaa9bc4b91c654ef62d2812293f327e49de8d1caa6b53cc09f81d70246082c0d79488aa6720e4a80881eaa630fe45c3552f93461de2a96c3f9172954ae08e881eaa530334229552597fe0b9c62755219b0e0b9c65654479076511aa8ec78f0f620c02a8cc6f510361b5436b83bd2a2f04f401a550b873a0e7c01a550187465402620c05d01aa3102a84cbd117c218545eb5505819a033c3e95501874a00d2a7fc54f0b0949e61aa829e86c70d041b14f2b8cbe15943564d1b9a363cac93c8d1ea9eb359c2748d1499fb197432f8cfc97f72fec62a54f39faa00d409f85c0a9e341dc1074af982ee2be430185a30959539e054852ea9c305dc1f254d5828a0efaa66c81d07cd2c6e4128b1aa8b3537c1f8935da9ce318a7b3ccef1a6e18546ba4eff847e1b0a778cc911fa2319a56dc45b08ba3bc255bc43f156d2b5656d866b15a93bce779845b08ca3bfa779cf6708ba3bca493c057124d37bea2c935d1bdd5326a6483f507ee2a9aa64cab107fa2dc2a59d52518c552b65d383f518e54c3e5c983f91859045e08a8117103d4b6e067824c9d8b08f406d4e83a80233b26dbc25711b524662b28918993336dc9364c4180b6114c1f249f18b52193248cc48511cf18547d046199fd227c218fcc5306d62db2100c4371931057600b886502ba181c1008619235e3524674861313562baa100c31f17d6005c0ae86070c3252cc76283a1299a239c987859910764b6c741820504023104223891891cf0c7c6c494ad02ba1864a59831f0742315413b843319de353c3a7861311ce051c57854ad8c3252cc1d0921c988b12246764619863e361c18f8beb29660c7c30c88211a6e3b146b38c550cae3114904cd890e9e33ba762c3a1241118661d083b88c1b52b476286190c1a33328f5c6c30a5e47ac27a9012a96752cc18f8b32a9731224a8854b78b26195c67b54b3863e0e6c0ae94c31a6e49fc578861919dd52c641b8738a95b345c567861319893b16560860b15a537d67638df509823b121f9c3f3172d525e0bd8600a8af0b94a2b548383b6194295fd49718a931061e48c40980320542df415d82ba4afc4d58c00a8bb0a3c16d4c0198020c7c9035459a6ba2abaa2bc4e30ef950963b282dca7df033422a531197ca09dc62552bf82ba005c18f8c010c4a481a459c8b3189d481e9038c54a20309dc1398b6a9fbf11f4a574d199a32314a679c6c90eed3006a61815c976b1d1c6c04b0b89d233fa505c48d1fbd05760ae801707420e6c4318b32932f1b24a7843138f2a483a0aec01716160574880899706262f9c6b085932202427c8c78cf28627265c0ae8b0b002e44048c780172202427c1898c0117a64c4465c43139042282c5ef8d03139a2ed44aa8277062630e24cbcb0b02ba005c5eb8cfb1a5e44048c791011a3a13a4364883d104210cc6628487139e3c244c88945132e4af2880c681257d05760ae8b0a8a572fa413b8c5282bb0c7c0ae8d370a562f9c6b084330cae44040c4452b802e219418f8d370a5605746b353138912545a620c6c30d0e5164297452b8b2614aa617c3fb18592c2e18f8b0b166e34dc617918f188227e459b8d15180233cc5f34c4194163102617c01710ca076c21282e5290a34dc59b8821002e4074617823f041a02445f58d891a2a198ca844b0b863e2c2a67bccf713a12c2e5858d869b3f543c1904b0b802e353c69b859110ca14ae5f58433166e20846c483672412359c32b8d9f135e25644b789170b6a049458581c70c8214ac13b83bd18a948260ed8421084a0d3c90448e791ce4c22988c4332a094bae244874f284949be067869aa413533400b81db290a40f401280db09ee1a0ca0f518fa31e195c32c8cfaa31f34743318d02a25f4224a194fdf891232e261bc48d186d33ce6978d1108664c32620cd3b29ea340a61bc48919612fc6416912e96171084988820a93f3164c2ca8d16861f1d143ca830e879315f42bc80da863f218c00b402793f2) (ReplayFast.packedGroup 6 0x59a612882ad0511599e3c99210accb19a448a56638cd217ea844d0890dd5598643d8064acbf4494035565d8d8e4be2b2dc133165159662439510acaf349c7458d68acab1d3c6625653967204c4586565182f600bc1524ae581ea084256acad515c9593e254860287df20e41f7441587220b9c20a54b18eda52c2b26c6d90f15592e36c87bb0f1559261bc832ca6030d6c980550f85ce4c24a8789b6ac8f178c80a447988f2190c288564588922c22b21c1610ca1590621e840eaaef10b4abb4f9d8ede13a42878f9cac7f0bd4212563d8f761cdab1dc04d016558e61ce83b8ab571574ad5550785860b24a8386f0ac6f13fca0f563590621eec39c56338b425512189c74b062558c62cc9371907605dc30044938c4a171a078c46d09de4dc42494049809203c2919c599246558be1bf829f2adf1b64ab7562d8fda5042b15c7ab23bd58a604683512b61589e19f828aa99b2054a6654238a8e508a798c35106113c4e2a684b09e233c4c16582c505723c42789cf1305560af47984f139e2e0ac47895625852e0b6a769c4870dd539a64118665135d399673281f103d639a2732ce6503ea3b4a743ce871cad588e74281ed1d1d3a1e74881ed1d0d22462a38890ac4339547268e570a8e0944448c46b096e2242b0fc26f04e2311aa00d401170e2e743a78ba4a803500467687538ea635eaa00c7552801288e5418a2304ee28da528c77314a1584601e9610ac3b0b34036561b807a019a6fdc18f033e068c6fd5619856656ea085c10b02d9585e96e8300a38b106c8e24ea5898a131c75256158e420a7ab09d2dd206d3aa610b8ea8ac230afc032560f823a060ab06c39308213cd63868ce487db394c7228e471c9a0fb47274b4787963cd2551cb47046e2a8ab05c32304cd582689f96078036435ab02c25d069a0a72b01c0fb2c030d1c1c455ff823205f2816c04b205957f607c824cabf7154c23984b2abf31c0c9bb88d713421d5aae0c7072b821272afbd1f5093a57d600680132041460e25e9182a9831b44a6055f38a921ea2af8d14905b157be088817ea4cf19ac93355edabb2540456555eb8a6e15caaf4c6612639579614a80daabb7542c01a81390775576636d84a70e7911ee40c864d0ca211ec60955d18aaa1422ae6c81d102e17fa4cdc99b0e21571e36c8738a9ff1b4ca60544d8a0e192a9e3cfcf05b54e7e21789aea60326a4ae352f7a89a1dda8e9c68d23a546ce41092f6983b198c30489c3183a3ba270bc3331c2d458663683f1189544b617e82f1002d42ae0458101215543fe077912ca0f7014487f5007a0e60a82615c51527bd2a461e591b28213088c2e68108951715149bc4a858a72173c9bc4a7981fa016483d4a7388e640bc95286d9096529b6046834d01b5296e29f846f09352886182830104ca1e22509c119278d2836111916092b703f435794fe8a4f03dc2a58527015a007c28449078da61e2a3f2c569122900ee54a8a3314da256c41295e5185629e406b80cb00ba016c1f883f9086228f4509930107ca0fac523843d103a2104803860714a61f945458c87120e21842c58a910ad64aac01d86610cbe0b9c5068a5b1442051c99880a906b6083c23381c72bb6245a483c05b00b2089caec939e8fcb017402d83eb103a29e43f2886115211f965299301148e573402e805b07ca017c3f287430e96561454247e594a615ac21e87e5120e25b4aea916b038e0b943c5878f10ba138c7e6864d14e51f963ea805f00ba016443b87e50f2630d416f86f90ec91f9602e80592ba21f92534c7ad0f15256e51995e514f2017402d80590c4e070c0e08227024a31fc1f2843d14da017402c83f9086229a4509928312b6246cae88466abcf254c497500780b601640e19055200d579651983fb13f9578e0738068abc31b649085231838e5752901c817102a076c9019230985728cc54a88351855577e2a38251112157762718788abb7240caea55d9828e06ea3bec2e70ef93f8e32f8fe2abaf073487255d5872210ac20855d38ede1f32ae8c35b05b13cd61e38f34ab9f12ec7d245bb8cca16eaae6c05d00b6572e40d881307d54706420839110dd21a601e8869238157262ea91daab8f54541728326ab8b0d4496e937c86ef10d41bb53858a724e128f6c21d23d941fe1e5907e967f02a42984b31967e2cc257ac43115e9280e4128a02a7a320949e84635907e18d204cc0530131570e410931cab830b149c550a180a642828e6c34b23994e9e02993a6ab7f0f149f948918e1a22449ba55bd899a00fc03355bb91a622040328005050d476e0c693850982408c4ec80110006476a6f0c0831bc156e641089aeab6f0dec17152e390424b8aadac22f116d56ce1cf83baab63040486a55af8c4a17023dcc43306ce119a3dbc7b70f7156b627b864a916f196c2c9812f0b6a22dc83655ab86964b12ad4c2350cc21aa2ad3c0cd019e1f3aad2c78b1fce1d02ad1c0a9284d5686044808f0a61567e045808f0ca154de9d68e2d2a6e3902aced275236214a2990c08b011e439c990559b82ea0faaaccc7630de9464640a881702450086045808d01a2464401055978da2564aacac9ff07f628daac9c839052e5252078c0f1015d564680682109ecb353c677860b1a6d2b6e56d8f6508ca3bf2ab1c23d2ac5062632b818887fb52041fe558f8dea206c40983e8ab1b))))) (q (q (q (ReplayFast.packedGroup 6 0x2a164ce8e630fba5b0c0778a850aba155c72f8e590b9657ac7ff8a5a950b26747318de701f20164542892b210a036c197835106aa393c72682570e0e0ad41434a8588d603e4b618539150a4de424e8e450b921c1c0d6935506aa3932b63ce5508d6267473094352d8a5b1c6ee56cf89825b3a9c3d38700f15c163808e552d1612e494d970397da1d5a5eac2d117aa01e2b80c2cf00d55bfe23789e9127242ec94d84b91ca95bf625f96f8adf70be40af855508f15be680a8e56adef063c84e52ad969a100420d8e47213a4ab40c2818f03d2091472456f588da3952b78c055112e408445f801309e55986b308ddd08ca3944b788e4701064084b79c2511c955bc607d83492756393c02c827f0116036c20d928d08a60f047ed8087150e39643e285530e76218416b8388a75702149d5566180aa067cb789661010a020c1e08e4f251a391ab78c987204221ec00293e0addf02140438e4f1cb2152c953566185163f6c84c80012cc15bb61548e4aadd703bc1a082b32dd31304a11502b81d6086481556e78a9e016407e92a706ae2174808808f1bce39843f59186adcb14fc29c8e591cb6023c53c56e1adc2393c85f88d712261e8c3b787731cb25b8e323902eadc3156402c834f254e106c07c86451c92085472285f523a24a4c1f08ead2c2d40ae3ec8703056a0cccb6f80850106002c7278e4720560a1c20d834f0616235c18289130ede1e8ab6fc33300aa408444a88ef049e095c4bc830b1c9e1e8c94590370ede105ca4256a38e0646dcb5156dd8aa6017c9538e4f04ae40ac1868e4aadb71e8c289876f0a15446672d86fd066646dc6f3806106b6446429c853d0a76395c7318e5f00be5b5c72481052022394c9da8e450bea40528dbc001001646dab6bc6fd0ab2017c399871f1c9a398419982b51bce5b548f180db1cb603e46ee84d92db25b5c72c56d9810e14dc88c56d78ab2017c38f8e611bce5b5406d80f91bba1ccc72690150bea41fe83f8e44adab0d5c8dcc45b1ca5443672281952219284e1138215042639144a5ce470422284a120c5131296394c10e82211c8e3914509824110a24f724a5c555016a030442e916d2a7a114c3ea876f0f0a10042b98e4f2372252ab67c5392d9e26c485d96d3893a5b462358e54ad9f0cdc3ed85390f4d5b3615f8e4a933b0b2c3ed83370e0214e44ce89b10f4d26763ed8701097e26743ad56cbad8e3942b64c92b11064a6c0038068ad8f0cdc07782a70982508c72687db0a72392c01e806910f6220c49a88f306e20c2c1868e4f206a1dbc3d256c5854e0b547268e4b2bbe5b0e25a8e54ad835b040c0817b0bce006c72e84bd098a396c7fa8ddcad835af46ee81b11cba12dc72a56bf88ca3942b5ec4bb1ca95aee1558e4a91e3095c4788e5705624dd2478c2570682392c154830d050e447c37e83c124ea39643b988f11cb63fdc018913f2d73119472448f18fb623c2b5bc7a71e1625d44d956b59bce1f5c3ec8e5b1ca20d244ed56b381f206b484d801b227e17ac72e924d20ce346cb58c863240d4bc6386846b0a8e128a883c5c90bea50bc72f858b0a920894883512b8a7a03a416487db234a01b238ed12b0c091c5e38e87169d5b02741084e9d828e0582705ce0b1c5a13047d04e0b896a12ec71d451b907a146a5e4cac907f6306a2f4c42d07264bc22efc5e90bbe207a5e0cbc1087e2f222f6c5ed0be641ca478c0ef11e12ade55b8ab29be337c470581931d5937c60d28df0991f17e440f451b907e210464745198a2a3a7428c8e5a8a2b146c28a8e58ad5f0cd483d515781d2455caf556ad831a05c2b55c2150b9e05c2b54c5390d4a12f42bb56a7803e12b2b52c5152bd61dcc4a5893709dd57ae28a95eaad470d0415d9118ad434b8419552a9867a4aa2939c43524e5571e3d595c68757551428483ab103d5a7e40d878327d55a7640f84170f1d5a6e34b932101b55a6608f81de918307b44604b13886a10a45895697898212d47174b1589963ec2512c23520d928762cc8b1494372874512842d14355a560a292e6ad2710a41c9843f25e15a26064824a94b34c7432f865d14b10c5e32f8316948b210441e8a44aa5f15a435653b98b2604bc2da4a1d885610dc50e4a8f88522a3a990c0d326410086016801900412c0e4108b02a5f7218c54b4ef5811e023477a4e67902e206c39b48e5aaee0b9ca9788e49bcf5a346f342dd852e0b726f3ca931cce1d0c9d18de69d0f43147e84e67a5f62a0a708c743098e4ee20e5c5950c7907260e481cb2125379e5448a930e96295250bd689142d37967338e869bc737947088de3061a379a708c311062a3842939c66124e55a46044808d06495a3e068844ead1b218454b4a39902e28e2b45ce4b0dd23952b44c3f9146d468e06491a2ad0f02340458449286149861d09566a247023c046878e9c2b023404592609c1f278489193669bcb379470783191c2958f641886d92c790eae019803107555a1636887370e821d7cb025683852e0dec3b082da987720c461d4c8786560cb4643911aad0300c42d3967f83be1942b3ec1030a6559ee59c865d169552fea5f82f529ad52fe01a81dd297d59e627d8530acef13dc341864aa28302340479140aceb0be49ec9673865659c607a80acacdf1d0480a878893a712349a5488b9116274ab36cc2d091a306ab35c6470d25) (q (ReplayFast.packedGroup 6 0x2936b8a8ddd0172031429a8177030a0f6c72b85450a8e397c73186af10a21a621edc3c11e2612ac72a86fd107246f401f83db1c9a0adc52656f982ee5c6472f96f90abe05d40c283c12e2e394cb85805b21d64ad4b878e5cae331514b7c4d5f86660ce47288d5f1c9d5c5e0bb805b0a6a14fc2a285471cb2397c731808f10ba404434c86af2e215c560bb81ad2e2a396cb858e5307b20f84b8b8e570a8e3fd41ab8e62ae2f46f47f9571582ee5c52b88c1772e22071407e8e5b2e2b14e429b8e572e27405472c57118172030c95a80ff0a7214dc29d853d1ca2395c72c8e5f1cc65b5cafd570f8172031429a84c50a7e151c72c8e63011e036c1a8834b1c9e394412b82b3050a5c36845806cae17117472456e588e63fca875c1af21d55b1eb088e4aad8b127494d86fd0e0e398c72682d124f2007403a561583721accafe4797ad861e5aaf5c2150426391472381b10bce57fa3cbc7972d7d460e72e81b121d51e5e076846f0a6e016407d92b92c2a397c9c48797042e08541098e531c8a391c0d8808b1cba40448c18e63129a42ec52d849d0b921c3494993d587ba39323cbd6151cbe4ae472a80ed08de015c29b808727aa127449290bb126e253485e84ef2bd60cbc3b787d50f2e398c2ae88510f9d4f562af84e30a5a4ae407d82d70dfa01e45bc8e4b003a0aac9ea8e4cac2b4ae407685370d4615c44a690bb14b617542e58e451cba06c49c45087865e0cc419983371c9e3934731825d05aa5852154c2a904a20ccc077855d0aae397c72c90872d715abe722960783623972843c0870a72015cb619087125642ec84290bd050a088c10f83c11c8a4754723508788de421c24e87071cc14b36b6180571ca203bc15f803d00d221ec49190992c0e393419982512dd60a1473183c10aba155c72f8e59259a296c111821f0b9239149498e46ac0f5b0c72880ef057e00f4034888311e621ec49185352c0e1bf4b558e630aba155c72f8e59010e296c2e485d50b96391472e81af2ca257fc1ee8e471ca60874b5756ab9ca20afc07783372d961f6c9708371061a393ab03d1031cb2155cb678e62a7ef00f48f453e3830639129c9ce4b16ce4a525b4ce4f1c963944192830d16d12d9e00e803304c2097c9c9825d019e03e407e80fb1ca20c945b34b6985822da25b3c25d1c9e0c3472e8e5b1c921a9401984ab095a17b439386c31cc20b045b353938bbe12ac0678078a70f01e4915c0f901f64556b5f8e489d330af474c4ff58a8a5b9472f4e999d3239340cb8ff500ba24a44969023110a4d8cb55816f02e2391c7248003016a0884111808b00ca394c72f8ddd06a603e41518a79202239845428e5a9feb3a6472681971fea377407384c52c2221ec44d816f02e20044061849a9feb3fd42a385451cc6397c1aa96e49feb4de472a4e99832e0ccc1e5939304a2503473193f711a6235c84c9023125a21ec9b1816f02e2391c0088003016a0884111808b093601947298e5f2d8637741ab8a791cb52d961518e4d286a397472a83330562392c1e5819704a250349fb88d7125a4de2151c35b0a2a398c07c8059092a0d5439082d525c20a7c15194351c9e007401583a31c960c9472e807521ae0c3472282bd0b9e2d943019011248d14563c9922b1d3239148aa8e511fea06149c98e4d05aa48ac3c98e991c8a45547288ff5030a4e4c72681b91cba151c07c8e55096e4de449490bb2046253428a83c1078e394c1a993868a2b01640b7817125460884111808b1ca6397c1a98a7901b6396c2aa851521fd4e4e19b85472dda1c341e5828b11a6235c811892d272605ba8aad22b0a8e0b5c72a94351cba12dc9bc8929125642ec8119085129a45540c293e31c9a0d0438683cb051a003c0b753e39caa0b5c07c93e307822f529f1c0f926c605c472380b50446022c8888e5f0aaa153cb018e591cb61f54af5515585ae4f8a7fac0f91caa48ac7258ff51c9a0b5403e50b98ede4a747274ff585524bc4386892b210a4dda74cce63245603e40d68e5522aa396c7fa8e4b00fa006c16b82d5227e39447268e9907824bc485c940ca2ab06b48aa93891ca14e2e88893559c9a5aecb1051559cc6151c91580f9035a395423596c3093642ec4a687db01de4552915c5c924563914b689354a457173c2ea922b1cba397c0dc93890a9e3944b638e5aa6ab03e40d6817d00363fd403a96c51cb5421e237853f14b612742e4900d1cc61c3472682d5286a39742e78e45035a581c0be500d8b92403491590871c8948ae2e485cf0baa397472f81b90d661a4c92e8628a10f03e40d6817d2bfe06049aa801b1c8e0f041a5835706a20d547fa80751ca2394c7278e4d1cb60a9c0778257210d40362e4855d1cbe172c2ea8e5d1c8a06e40be801b201930ae23596c30a72379c5428cc90dd2394407787dd27161c1c72683552e16155c72c95eb245630aab85c0f900b2036ab81c0e900d1570619a8e52a7175c0c24e4cc9950a247c72e8e5508d606e407c96c30a72392cb4582c52b8239341688075003a49e437e938b09392a1672a846b1cc61f5c6648e4a923f03e402c8e5508d62a147288e4b123e398c3eb8cc9858a5c1248fd68b1c96395423584950c0e1d0c6f396c30a720d2cad58e5f0b96126c492891f18564f7c72c85130aae4d6c8cc86f70c063322b84c2c51c955c1e07787dd0aed) (ReplayFast.packedGroup 6 0x45e473187731cb249d480a972f202a40bc2d086330b9249d437e84732d663bdc72297311c8e5b8c72f85fd044606e4318869d0cf115d602c80f9254e393c19c8e4b04a209fc03e943500f206b472e8e550032007c01b8e4501b650dc1e582ab06ae394419282851cc60c34467962116c22324255827d249a12245b140ef81de393416a8727253103be2a98e590a9a396c2ac853500b203e48bc8e6301de394416b96bb2e4103be1a08e4b04a209fc02a8e59010e397c72d82b101de1f6c72a92b9227e0a1446788d7219624dc4a790bd27da19bc2ba517986ae4fa42ad802d01b545366f387070e06395c8a68e62a27f0f0407c8e4d0796391489f81ad22f15cde20581d4801f088402983d11c1a42f486490cb001e0a32706c00900163832b9ac08527034e047255733865e0d1c1a48e4d1ca6095c1e89731851a22849b14a098fb62822b97ce630a8e15242a18e571cbe39642f18e5d2c9a178c817924d0d021a347b343638a860d8ab95c215042e5aa6722929387ba394a47ac0850e66395c02b87211cc2037406780cd01924a4c6ee80fd01f24cbc72d8e491ca214e43ee8331061a0b044778371043223d472f894f2bd65aa472e529384a61ccc72b87211cc2037401e84c7058e01a443d887d25262324728830d2d1609f2949c1031cb64a4c29c853d1cae1ccc731529381fe39240818e5b01ba226c491803d0dfa0214b958e5723ca27542e480112526030419d833d1ca6398c39587312a5639140c685d502d6397c1e09108aa570f740c1811b2a554a4e0288fc9130e391410982171c8e394c1ee9292ae57040c72d803d0e4e398426c97030dfa21ec4419099133e5ab472687330e4e398c73082c709b21f5cb458756ad5b094c19c82ad050d586e0818e5b0a6e14e429d853d1cb2395c72f8e6308e617d4a49508ba11601a2887c0fb1bba00f407f8e490206396c06e80cd042a0634b958e4d221e14dc29c972d1cb2395c14f82a52bf60a9c1e085c900ca4234b56510f81ba03ec6ee80ff1c925cac726818d042a00f404280cf019a443c72b972f053e0a9415383c100ca3f2443d833b1136394c0b883d707be1724a54510f81fe392407d8ddd031a085404280510206396c06e80cf0982476c2ea961b0b92397c43d888510fe261c4a78a4d067a394c731916d10ba1f548878698ae5f00cc06784acae5b14dc29c853b1cb2395c72f85ed2bf55cae10a8339127958be0c2818d27c705ec72250ef86620c3487790e0a6d7155c2a58e631cb61c0473082d305aa5b2c6ee534f8b9217549f151d58446087c10c8e451c8e39248ea92cd1bb944ce1a9802f023e44cc40f9447106e0a92899c107006200bc0b1808b0b920d4c02e88130e560a941e0934f226605bc452892d2356395ca21901122da4dacb1787811ca239642328a5b1c925b0c95a51339c8a065c0c781931cba39246ee961501f244cc302534f87ae0d4c12e841b06121e0c9a7944720ed5ca6491889b2e4e0f041ee8e45032605c2b93cfdd1f9e395c37e87210942131c730572587820f74b91d3631c89413e2fa8e5e911b14f472d464590ba1e14328869a8be7106c322805f0ab24a9c06e85f31ca203ec6ee888d12cf24f4726488d9fce0de4b0292e110720f5c396881e8be7106c3228559254e223472c90150c8e259c2f990770f0e413a446d723083619142ac92a701ba0d3c02980870a6e225c45f888d1cba178c72a92b9095611b4277803314ef1dbc184488d80a6106c0468191111a07a49638a77251a006c01886d92a655c8e02992752a764a4472c80311cba4b1c0c881e911195c86a1a8e550a5a4ae472e971f89922de275ac5c906825c7475a8e4aae3b234c81183cb02e15c6e008801302da22841435719925224ac811908502da5c460078286aa9b25344a490a72a995c3e15380791c96007cb8682ab1c995c36393929909595bde2608e9b270b1bf438387d10fda3982997c05901f6036a59dc3c107ba5bdc72249658892187622e8e5288e313042628e5b0d5e397212cc61d1cbe11c42e58e5d035e392410c85d10ba6426425883c1030a014406e845d1ca60f7472682b700da220444288c5129e09644c3800b0509096610c80dd019e032c6c68d8f0666357c1a08e5b0d4627ac11d857108c6199c4d789d1137a09643f087070511187672f84710b9639740d78e4909822592238ce5f096211c472f89710d3a090c72482190cf911c6b5e81770962248c2388e490c3a259672d81032d7d18763518cc688e3061411392b5047a03fc12181af0982394472e869f0b962cec9c29379093625942308471265e1872b7cc1031cb603fc72480dd019e395495c95bd099a21ec442891d129e4fb42b886330d3a1a8c3498e5eac5339440c280dd2d8d449626382cf093a44940364a4d810a0cec85e44b180b606141e085352e2a37745268e5d2e2212c472b853f0a8e5c3c72c8e631c9a023c1aa80da896305dc29a84b100b605dcb8a8a4d038a5c5c72d8e5d1bba02e40c283c12c52398c2a185491cb2397c04796f923c60a6c72656298dfa58a4399871f1c9e393473088e3056e136cb8657178172030c29c85370a7614f472b8e591cbe398c04795fb2b565b5c7284a4dae2a377405c80c502ee06141e08a4d1cb614e429b853d1cae396473195fb1caa1bf439995bd1c9a21ec15b90990515))) (q (q (ReplayFast.packedGroup 6 0x50441e08e5908de296c279863316de30ae7228bed87ba46e25b7c5c91ca2017407c85d51cba397c53686930d660412545c03d0e42157c5458e550ede1334b81887b11b2247494e8e4f2822396428c853708da13ba5b1c7d70fb639841698e5095170d542ad87cc950b3954235970494f30b4416a8e51133a398248fc3251ca614e448f8e4d06a61bf49158a791cc61c0473082d5252d29e637e8539123e393450fc9771ca20b4493c801d270d25de07796b8923f03bc7248059123e1c343838e631cc21e5c72c897701f65afa4bbc557011e0d5c06d491f84a203bc72480ed031e085402c828911a6408c0b8816b2cc211942ea92a30682394472f808b1cc603ec80847a585560c9472980ef1c92063c10a805901fa1e94726891f11a6235c811891302e2175472f96e70d5e153c8018e631abe1f546f5491f84a25034144832f06661c1c7288e6105ae43d23d2c0ef1c92063c3d282d12d7d1e961a980fd01de392410a91a300f229e472a801d1cbe11ac14f85d50dfa1e92155c3251ca603bc724818f042a0a9c16282ab057a468c7308e4d1ca20d4c07d8bd500f239547fa83c1003a11ac14f86fd0b62396c53c8e5f0baa1e969e081708b63395423583c106a63fd407d80ef1c92468c0c7821500b21e5c25a8e59093a24a481181710baa580c1c08e5f0aaa445a2bac3c704a20aac19f82850a2b234c8659023217a130e004816a864b03bcb8542a385aa0d1c87a41ad878e391207cc5cf1d3103be1518bed01de398407c8e57035a50d472e84c305462a1472983252c1239141e38b6e864b03bc73081ad286a397407c8e57123e396c72a82a3150a394c6f380590782392cb4583251c8a435c00e8b9d274649e45d087011cc50c9611085cf16c63a644528e51125a0d1c54591e31cbd03e607c81ad81de5c2473040f9854603e40d683251ca20b441a39196864b145415140f985462a1472980ef1cc2379c07c83251cbe156488885748a2b2a148dc43259856391419285150dfa0a8c5428e53044203e4a1a8e5d0b9a16c44bb8f0b1cb6287c7fb45b185464b8472783251cc615240778e6112f216c42a685531cb639643eb92a88b6325e448882a325c2393c04283251cc615245428e530686088402980ef1cc2379c07c939322220a8472883c10fb24d943d292a905ce39642d884731fee396a615c2a317db2a145f68e528a2b0a8c5428e530a2a2fb616885748a2b398c2a482a3150a394c1a18e45044203bc73094351cba173428a854d1cb61f5cb5b4515854603bc7308de701f201648888a6d2d161bec5b442a3854645e472e42a381de39841518bed1cb615446f380592b620d2c28a8e5097db0a8c0778e611bce03e402c891f1cae156c06d82a306ae0d2c2ba8e52864b156c0778e611bce145472882b986964cba151c0ef1cc2393473182a3054e395415c8bed1cba133c1924bed9cc60ae472a80ef1cc2393415182a703720c942658e5b0d7a382215cce5501de3984726870305460a9c07c87d50fae1f6472d8e511c965a2c9bb88d7125a268415c8e5d0372585435e8e5f1ff6152472b84b908d65b1215cc4cf0eb10a8e72680f90546398c03e80ef1cc21c0c1a081b9035a397472282b907960a2c46b89a10e063954267968b0eb10c96725968b2bf10a8e72682a31ca20c9472b855b0a2b03bc7308de701f20164b6a80da864b03bc73082b5286a397426187070666392cb45825122c50a8e0778e611bce0d2c07c83890fe6396c6648e570ab64cba077c0f901de395c28a83251cc6394c1518e5105ae2d961a590e881df03e40778e4d05aa5c3450fc01f00f103be0778e53143e03bc729827f01f250d403e80791cba39540c281ad003e5aec72283e527d20f441108e6316de132472d8eb51fe50a8e28a8e6317da397450f82a30a8a14e472f8e5b0fd64012151ce550546393428a8e63210e40349bc8b65125639148428c2a97db287ca1a43258a2a398c5428e4d17da0b5c7258e51064a15441548e5a97db145473183571fea40345428e4d01f250d472e8e5526f224ac8428bed1ca20ccc5b28e45185758241e08b6097db0d5c8744a8581f2507403c941d06a603e402c82a705a20b547258e511cc2379c82380db1cae2a142a88e5b18563952542cde700b2398c54287010fb2396c8f1900b0a96397c72e8e590986172c52d8bed0eb550761a980590032392c72a941d054e0b4416a8e511cc2411c72b846b1856396cad88e630fb25c12a0ec01d06a60a7ca0e8e610e4e1c8472b85151cc550761a9801d053e39547258743208e5a2c16293a31cae12e45bf504780b203e46f3835301b6153472d855b1cc61f5c2a98e590e86411c3fe8e550a5a4ae42658cb6a08f016407c8de706a6036c2a98e590ab2397c2ad854d05a2580c8cb9047037206b443288612d423974722852f0496114cb2791df0b9a083c20d941d161545c68b8817081df03bc192517983721afcafe513fa4ea3962870c4d31ca92d8e2e7819702e12d86a068e4a943f0b5c2bac45b1ca10c9607c8e4b04a209fc02c92a71c9e0ce42ba82a705ae3944192913f061a0a1446788d32182408c870840116c2395c28a8e6306ae3fd406d900d01160064b478a1f1c8e426c0bb972296c3016407c92a71c9e392c2ba82d71ca20ce412882a704fe44fc14288cf21824a743b788d312ea) (ReplayFast.packedGroup 6 0x3fec25596bb0d3a17248da8286912306142f98e5f2d7622449ba8e5d11ae06c44968e450baa4bc286ac34b21a94f7e07281a100cd4a860778ddd1c9a0adc72686fd01de37742628547034a45bc9bb8e4aa2df235c84c892d10f61274003806aa22706bc8614cb785ae0b4439d4b79898203a42a3833d16f20894111821f0432394c7228e471c920d240458255196e1bf488982a728463934169900d9cc208ec7254cb781fe0d2426080e90a8e32dc88982a72846393416983dd1cc24034152511381fe03a48cb8389035e1f5472e85cb0d3e444c2504cb78e021c347308e4d05a60f747754b79898203a42a38057067a02144c3887b16d3392c01e840900d12a16970829f1c9e093c4adc33d2a8d0bae07486fd0f6e3774260895b1c9a0d1c16992e126a60a7c1c28e4b1c9e15742aa824f061600f47318e59067a1dcc17588dd10fe0b0c034495b8f6e377437e853901d2015c3868e630aba0d2c3e6916d0ede394c4ad911b01b6393c045825711b6391a4adc33f00b63914110893c8f6f03bc16b8e4923461e5c72c855522224cbc726834b0e1a398a23cc0cd0aaa1e14a82847910ae4b7419683028be7153c07e85f31cba1abc2c5895b0f6d23be042830d11dd256e3fc89208f6f03bc72480591cc2379c3db895b1ca11ede73082cb150a01642a780fd1bce036c2f98e5d0d5e162c0778e492bd60b2c72b835506a21edc7268e4f0d320abc38390bf0b92179cb8e8e448be70b2c0778e490be62da47288b792dce45ca5bcce51150b398472b8e630fb2392c1608a8496d301647308de701de39244add18b0c3917ce07e854f0596395c02c8e4b12ee394416b91a31caa036c888846b096e0d2c7268e632d76577a165c5f30596398400f889f124325dc72842cb8be611cc72c8e5508d2007c016855901de392402c895b1cb614b428c80e90a6e132c55c8921252257ac37e82cb01f64444997911b00f239341978e4f054e4eaa165ce5b0e86016472887dd0596116c65b8b791ca61ff403990109243396c26580e901de392472e86a50ae2253449093df1c95256e2f98475006203bc724895b1c8a45bc2fa8183254211741ec8e5292b717cc239895b01fa007c84d80ef02c606fa4adc53112b517ce2ac80ef1c920164a9d84ab0b92178c2fa8e5d1c8a17cc72687330e4e398c7308de727ea4fa472d80fd2bca2da29f4c53d27d14fd6197833727e92da67308de700b203f4536911127465a2c5b453e9842a014c07486a50fae1354aa685768be754ec0778e492e76396c9f496271cc21c7c73183412d7617cab13d3e92e76396c2ac80ef1c92379c15785f3065e0ccc9fad32f1ca117cea9d86fd0ab212ac2e485f51c8a08549fa8e5301d24eac6f08e4f0be6391a9f4d73b1cb603bc7248559095617d472282150b9254ec37e80c50a7a398c9f48e61055e0f2c8b853f587a24fd4b1342af855e392ab9dc0ef1c92156425585f51c8a08542e4953b0dfa016407e8eb51cc64fa4b738e611ca6379c1e880db02e20d444518e4f2e7342144714eb581de392472282151d695c8e9f48e6081db172425540e981d203b4b27572181de3922b82c2b710d55b768fd907aad8b25dc6ee56b79cc6396423993e8ad67117c72456a1a7e6392ab47c7f30b15598696e8308a32b0c2428884012329597e07580e72c9f39240778ddcac2b438403556098e4e0a7ab01c1931bb957f60c78e48abf30b2c728543588123772a0ec67d278325d44945393832639129c3c19f1c914de62a385490a86395c72f96471cb14aa62ea84a0a52f43a4724529590f6226c8e751fb807a392a8cec3c71ca545e6b50919c9e0f4e9c7838085001a393c25186fd25c145ce22f8e52a2c7511c25550e988be394286bc05f1bce036c953832f06a60d247278e4d1ca2095c8a6828701ce235c48991730ee65b7472c5047868214d43d3500d805e379c1a9826104be0f748cc8e4b030605ec29a803d058e17240c2900b1cae1a2c647500b8e02131cb2f84a09fef01e46ee4e998ab612ca6f5c33d1cc60cc472888f5221d2dbe6f38b6f1ca6332472780c5016e0cbc3a181032222276c2a8854b1cae398c72c870108de37ac6ee8e092c0a0a9c9fb8e4a9c130f747228193224937ae12e879e96df0cd41a18b6e99930cc419e8b6f9ca2398c08185512221231673088c5037603fc7258ddd058e0d1c6f3805d0476036a462c2d101f64a543cfc2d1068e0a7c73093a31caa5a2c72582d1068e379c1628b7f099612e472d89db1cad1d5e07787059c921bfe1ee861c88130b0c725425581fe466211dc539007a1364b818885129e220c4cf887b126a248c074823b1cc61f5c380929b0aee15cc3ab910308d6197c291893f13461e7c3d3833d23f508ee29c803d09b25c0c442894f10f624744538923068e155c2ae8e591cbe11bc8818a5b0b9617542e886fd0e0a1bfc2e48e5d1c8a08ec4f58e49035e102211dc6fd019e00f426c97031102231443e88c910f6247445380e9068e36346c787d50e8a10240c281af1c920864351823b26e6118c33383871fd60c2c12a827c881336346c7817d2ca257fc08383dd1c8e4d9c729821d0c6e100c20481d3223a13b2545c2a706aa157c16a82d30e4237747288e4b007a2a2c72b84c10a725c0c43d88d9124624745b792cd2d712dbe72883550f9a1dbc94e8e4f1f9e)) (q (ReplayFast.packedGroup 6 0x48a47ac3a5017a005401883430676398c72787330f0622c6a238e988f3b106c7234679804600a407e913086ff138c05e8015065e00bc15292af23bd02f600a832f020e008c014802f017a398c1a1833d066e394c7278e51169a40d420d84011c8e392c1bf829d054e0b4c1bc82d11cc2036c6ee8b6f007a396c26c823b2e06395c43d85590aa6229c72f93671cb10dfe00a80bd1cc60cf47278b4d0686394c20d8e47006200a4011801b295e100408383c107ba112472281230b520dfc72b9075205e397c72c93671156429c84e8b3b0326593a1bfc0310052008c00d8015017a398c19e8e4f169a52bc1a18e5308360f7409185a50b52391419b8e51206a0ef4197837f1cb21444b7d9013019e152c1c48e5f1cb60a5c5b1936b0baa35121bfc0310052008c00d8015017a398c19e8e4f169a52bc1a18e5308360f7409185a50b52391422483c11c8e0cdc72880c1065e041c1bf8e5f0d2a44a472d96c30c8a173c3588e5c8c8b19e40b9437f8c6e17540c3879d1a7102f600a832f020e00bc05e85510ab615742ab8e5b1cae397c72c837f054a0f04b6186451c8a17545068679a04a296a322c02f002a0cbc1bf82a5023204741f183dd1ca65714b9f437f817a156c72b85571cb211bc2ae8e5f0aa2396c00a80c5020e00c400d802300521bf43908e61097e127449288a906fe1004a579367017e0484723437f817a1f1437e85571cb2157472f855b1cae00541978107005e0c24727833b1ca6115c88a83c1030e391205ec015065e008c014802f01b602f41848e4f0662394418188f51c950c0e3e6837f053d02f6014832f0046036c00a8031003600bca5780bd017e0a943e6829f0fa60dfc22495c11ca102fe3959588817b00c40148023003652bc2008015065e041c017811d0b5204842d28e450a22391c72c80bd0dfa1ccc72b84211c1e456472f40bd854a1f4c224937d2861005605b832f020e00c400d8023005200bc7268341067e0ccc19c8e631ca639447278cdf1cb60054a1b80db265e39246ee80bd080252bc20d8e47017e0c0c88b8e4b253e1f3c3e6803d055a397c42c86a30c8a04742d48e450a22063472c90f32b164d9a322c6fd018a02dc40f87290e2e395c73084c123d24dcc72c851326b502fe72683391c9e0cfc72980bd083600c40148023003652bc00a83411cc600bc3c180bf1cbe19142d294490bee048a322c85d0c8a16a434d40bf9c9a0ce472783411cc61e1472c876f067e394c05e841b1c8e10041998e510052005401194371c92337c72d80c50182041c01886a30c6e4d9c45888bf12f613cc33c846f0b92524c72b40bd9c9a0ccc7288029065e00549978ddd067e394c01194371c92337c72d83391c9e0d0473180c5016e00c401783090f06113c91683a5288e21744a487bb1cbe047474c8e452b92395a00ace4d067e394c197801508a60d0473185571cb2157472f802319be396c19c8e4f067e394c08384010836391c31b9367116222fc9f68e54802b0d0473185571cb2156c72b846f0aba397c0118cdf1cb60ce4727833f1ca6031406080bf017a0cbc083802f0f820c24200841b1c96391c128863726ce22ac458801512f600f433d8ddd0d465c8266fc3411cc615446af4cc999920ce4726494990b21e0c40f489f8aae1e0496745df834a3972130c89f0bda397c12f82610bbe397412e8033003a12b47318e4f019e154c72c87910ee625246ee82d500f1252634f84d719be218c675489f806612ba345c70306820aec14388d71226411a012c6dd0dfa1e4c019802f003a03a40128e45030605ec34584a9106e061496e9073299e393c7258e4d113e3774b9e96ac804b14f407486dd0dfa1e4c01980532dce0094726834704ba0a44393873526d2393c7308085067a1f5c44a898712f225243d1876f0ee639642a992a50a16168428996fd0ae50096b7380e9049e00ac01283412e6202140438e4f1cb20d142a98e4b265e036c6ee80ff055a3924143818d2e7b426443d90f2ae630d04029853d01d2093c85e90cb07960a32b73c02b004a088c10a82211cbe39247298559286d51b61d1946d18795abe1a085d50e1a5cc29eac05300aa4f5472249658a7a151c2a18e5b1cae396404789da80230d5401e82a701d201841698e611bce1364b738069222221ec07f837f06f2248c44d89711c92067cb9e8e452e760044b57910f0fa2393c7f389651f9d5cf6724973d0c395cfe19d8e4eae7b0d541ee910927de397c42c853b04321a8c33e85c92a56098439582a4ae7739240b18215239e05ac0dd8e530782113c8308a04ac4f088443f805301d22934727808d10f6248c0048011130e0cfc19a8e4d1ca2589c6ee96af25c20a9c1698e4b1cc25b9c888971d88ba03fc72456e78ab608ec72b56af8dfa1ccc4ea8e56ac4f097416892e10e421e7aaf2c0e92b7b56f472a55e38a7a0d0c85e554d8566578aaa3c0e90abe396428c85370ae14fa62ad834b265e00646f3889f1cc146d66f38e60898739341288e5726ea235c49688910986397c2e585d52d5d130e7268e5704a24dd446990232196151c1a0818500aa03bc72485f31cb603a4b108e5d036257ac72290bd0796130a448d2f11ca90a8e0778e4902060b5c03e81850be6397c10c805923464354731854900f2007c72a8e4b0ff21bf41518e4d04a20d044488e570a9a) (ReplayFast.packedGroup 6 0x304e326851096c301543b78785127736dc72745818b02397c2a285411cae396444fce99113e323a2c0c9b31cae14e472d85810a7e39622c0c93b0afe1604609935b0f5a207c2fb8698936717d474c467b81f2109c08c8e47043a02f472680550106047408d80150062031c33d8e5f136614e429b8e571cb217d439495fa936700c408d811d01f20464723821d0106005405e8e4d00aa109c0638029004614d406d867b1cbe396c95a9129252d24ee3e687d10f02215c40f467b8a8a395c39491aa884f008c01480dd01d2036c2a88e5a81f30464723821d087a02f4726811b002a041c0118029005e398c07c80dd01d2036c72d854d0a9e152c72b8e5f1cb21c3431b84270b96397433d89b3127657cc4f488df8ede2494727467b81d2396c2a78e5f0a96396431b80b9115a25d40e9867b03d21a7411994291c91109e96993c113cd03e673180f9017a393402a81191c8e020c00a821d084e225484283c516c1109e08d81190a92151c2a18e5f1cae396481895fa81f3398c05e8e4d00aa046401886fd084e20dc07c88df0a7a151c72d8ff31cad237e3b786fd1cc6391c10e8083002a22544bc87a881f30464723843d017a393408d802f124a393c1e280f8884f1bf473181191c8e087421e80bd1c9a0154041811d023600540838031005e207c36c86d1124a393c21382570816237c17482ed0ee6396465b80c7275622b40ea86331c96404c138885f194532de08d81190062152429e85471cbe396c72b90311fe5237e0418015020e237c86088ad111e07542a385430c66395c8178e58924b108418440f991c6234c48791ec817b02f40ba83dd1ca603e414b845b08ba39441f1d1971c9103e607c8e57017a0f740bc83e30232391c08e80230052249406e80e901b6396c2a585510a9e39643298e5f10be18dc66d8d3c924b00bc14f82a701f2395c08c8e47017a0f74729821d010600544928e5b0a72116c72882d12d86392c6ee803d20f5249608c8e47017a0f7472980f91cae00bc14f89251cc6008c01495b12e15249602b821d0106005401180290a8e031c45689750e6a396c49280db14ef4ad40819154924b396c2a3821d020e36346c7854b0a9e396472f863703a6279c33d85cb24e51cd62a382a714f23774b6584c105a60f543808e6081f3046472380bd07ba046c08e83e3103e05e4018872d1d3257ec2598e590ab2397c329885f0c6e359a05ec11d023600bc15280bd1cae039e3968735103d02f608e811b005e0a9405f8e630dfa0a7408c8e47002a125407c85df1bba039c05e821f1cbe15542a78e591cb633acb6540e78a8e041c01780e901ce396c728854b0a9e0b4c72c8e5f1cc211bc31b84c7093a5bfc4928e4f115224dc9b388f589e61e962008a76817b02fc2ef8ddd1cc6151c02b82a7010602f41bf45df892a03bc65b915481f3047408d802f054a02fc731829d004600a406d80f91bba29e407e8e5a81f300a401180db01ba047408d802f054a02fc731854700ae0a7415381191c8e020c00a80bd01f20dfe8fd907c81f300a401180db0426392495a92c52d9502f605f8e630a8e1bf40418185030220dc40f871b1cc2131c1ea821f1cbe179c2ef4015805e0cbc00a88f51cc603e415280bd1c8a046c08e80be817b00a41978023017a23d4731802f002a03e415287bd01b61c8473087ab0f760a741bf8e570182041c3d28d391bba064c707d3bb02da397c2e485cf0d323974359973a9a7303bc16880fd00e639247288e5b031e1f7425f8abe999328340b581731cbe17242e786991cba1accafe47a580520cbc01180bd11ea398c017801501f20a943de80db0e42398437e837f1cae031405b88a5204624b4440872b097e5b4a395ce5b256a040c07e8e491ca237740c684c72c3903e647a8e6306fe395c05e8015018a041c01483c1074a03e437e87210e561eec3de80bf1cc2511c08e85a91c8a1a6c72f8a0d030e229472c892d0f0a4aa472784bf1992396a07cc3a5078223d4731837f1cae02f43b78015018a02dc197802f053e0a9c69c8e5106620cd47278e530f061e141ee83df103e3964722812108de391c7078ddd01de39247258b3b01f2227472e89370f4a13bc95c8e5a9c1f064c6a2d1fb216d34e616882d31c963774730801116de396a47ac37f1cae02f400a80c5016e0cbc017879306860cdc7298e5111ea39642378ceb07ba39148ef829f05a20b4c6ee8e6103261c048924ceb9cae0a9414e86fd054e32dc1698e4b1bba4fdc73048f5866e39441a18e5306fe02f400a832f005e23d4152829d05a658f422a48f5817a0cf47278787066e39441a18e530f260dfc72b8015018a02dc197802f07820e941ee83df103e39140908e4711ea1bf414b873719d6377415185b11cb533ae0c98ee71ca923d614f82a705a2392c6ee803d032642da1bfc0bd002a0dfc72c88b11cc60d0c47a8e52916300c401792af0e661e041d288b091eb00a4197802306fe39642a980db017a0054018801b005e0cf419b93f51c9e39443c3943711ea0a9414e873506f20c04a2490612a5606ec50248f586fe39642a980bd067a393c3c38031074a458a1bfc0bd002a030405b832f020e00bc271837f07820e9447a8e5307ba39146758e63066e3944725878923be4f5c14f879f054e37740c9803d219a05aa675ce4500621ccc74c85a52266)))) (q (q (ReplayFast.packedGroup 6 0x36406681191c8e047408d80150062008c01480b50186087c109821d1cbe3924729901101de50dc1a98e631bba394472682b301d6395ca1196eb098e11c472d858b0fea3982075d0d70bea398480f84b2817b0464723803101d6101472b80bd043e45a472f40bd8052008c07580db045a392495a82091cc6095472887db0a7a0f4c06e80f91ca602f472681191c8e020c22a96de845b08247318cb70459115e2fa8ff2845b0464723821308aa08b472c82091cc60f4c014802301d6036c06e80bd1c9a01540418015020e00c401780c7112a22b44bc93ab0f52393c3b7919488ab101472b80eb006245ea202c22d1cb2082473183d30052008c07580db01ba02f472680550232391c041811d002a00c43868547080a3924109889508ae25e4609840d8ede1ea2116c2091cc60f4c014802301d6036c06e80bd1c9a015408c8e4701060054083802f0a8608b472b870d080a392410980c7112a115c9d588ad12f2397c72793670f4a1ea2202c0dd01de4ad41f0d6c328463772116c0eb006212ac1048e630a8600a401180eb01b6037405e8e4d00aa04647238083023600542e490311cbe087c31b80c712ea19fa104c3d30052008c07580db01ba03e472980bd1c9a015408c8e470106047408d8015006208b4276876f0412396420683e10b02207c3c1969f1c9e0f040bc8257223e233c86590c1126e42f417681cf08090f8611680f91ca60f8422a440d8232046c08e80f91ca613b41048e59045a1bf4394840d1cad08263c087850412207a276c22d07a600a401180eb01b6037407c8e53017a393408e811b02320054018953d0f9e1bf439487170faa395c730840d1cb2304c28585130afe442472d83c10a7212fc2b9910b051510361e98029004603ac06d80dd01f2394c05e8e4d0232391c00a81070a7e103472f84570426392407792b52d8621ac6ee445781063f6cafb83c12d81103602a8083043e3f6c06383c1115a115c2009366845b0f4c014802301d6036c06e80f91ca602f472680550232391c041811d023600540838031005e216442e881f1cbe087c1168e590a8218dc0638895112e22b44ba9085117e4d9c33f84010b9210141848e4f22ba447a202c76f0db213cc74c846f1cad0f4e01480eb017a3934b768e51265e074a116c7811825082642c83e127d503ae05e8e4d2d7603aa0e9c2b71bb903ae05e8e4d01d619ec72781191c8e04740e98e570ab2154c2ad8e5f0ca63964731821f0c6e1dcc1e98d6083a7082472d80bd1c9a03ac33d8e4f04ae14d402a81191c8e020c00a81071b1a363c1168e630aba155c72f8e59043e18dcb61846f018e42f444b9021115a42ec45f870b0e1e4d9c0e98a5b09da101420685d1223908b612b85350232391c00a801b26ea1c3446b93ab125a087c46f8e5f08de155472c420981d619ec7278535019e03e472980bd1c9a04647238015005215348a3854f1cae398c72f870d043e4eaa075c0bd1c9a0464723811d01d2109c72d8e630a9a153c2a58e571cbe194c72c870d0c6e5aec0758ddd01ca39248898e5d098a4a8466a40eb9c8e03a472d854b1cb2153c72f86370a9a398c0778e49041203ac728822d05461cea116c0ef1c9239340748e5b0a9a395c3868b41045a2b5c2618e4a8cf714d405e8e4d0232391c00a867b043e084c72f8e490aba15642a780ef1cc6395c72d8ddd0e1a5b0cb82467b8a6a033c05e8e4d00aa046472380830236005400d80c7112a42f444b88ad210a25e485d88bf079a398c33d85530aaa152c72b8e5b0e1a237c0099375054e5bb472888f50ede42bc3d148f5805e0c241de815f0711237e29a80cf093a275425e8ddd2c0e426a33dc1191c8e020c00a8535017a393402a80c7115a225c45f83cd1cc642f485d80cf020e006c0178e5907a60c2420093671cbe15642a78e571cb61c342379103093a3774b60817521350f4e72c8e630a6a020c00a8055112e22fc85e90bb112a25e43b783d30c6e397c2ac854f1cae396c386846f0f4612742b384ee87a714d4b7a84f2879b14d4083802f0ab615742ab8e571cbe396431b936708de23d207cc0bd1c9a015408c8e470106046c00a8107005e10f410e80f9084e19ec45683cd0a6a156c2ae8557112e395c72f8e59117e18dc9b3846f0816237c27943cd8cf622b407c84270232391c10e843d017a3934041811d02360054014802f079a1bf439487171cae398431a893b1c9e24941e9876f0f0a397c72c85450c6e5bc249dc21d002a041c018825708164eac85f81d50a7e233c3198e59218214443b782ec8c6b0ad415d8e51265e37721e9c9250f061e1440f865119450f36014802301b619ec45680f9084e0464723821d087a02f4726811d0236041c018802f0b02323c1e68e5916c224948098e4f0c665cda1e6c03101f2323c4d98e57084e04647238083002a087405e8e4d00aa046c08e80290046036c2c08897117e2254470867b121e22b421e8107005e3634237893b124a1f4c727885704ae102c84a91ed05d2207c0ea843b07a60f343628634927701543b784f30c66328c40f87831275328e42b85f70d35323e07c84270232391c0418015043a02f472680550062046c08e80290046036c2c08897117e19ec456843d020e00bc72f8c8f1cb218dc9b3840b1c9e24943c1876f103e13cc2378e570bf23a62647ce4716c2) (q (ReplayFast.packedGroup 6 0x462076c119017a39140b6919d01da377429a83030062008c014820901b64a9c1ab972f1cc63fcc446420981fa0b2c72d853b1cbd05b60768ddd01de392405e818f1c8903b605e8e4502da064c076416d8a6a0c0c08c83c1005200bc0b680cd0412398416682bb1ca2444472642098e4e0adc726416d854e0a7472682bb05663984728871f12ca398a076c0ed0172030c29a83030dfa02f47228015020e00c403684ab0b9205b481195bb1c9a1ccc3938e631cc24de410440ed806214d408380c3017a391443d889b01da05b222ace53254e393a202c0bd1c8a008c0148404860700c418184ac880b462c0818e5322220f4472643ed8faa1f6c8b68e6287a700fc07491570ae6396428989ca860704641e080bd1c8a00bc06c82a5035b0f2c72641198232156472f80bd1c8a14d4111854d1cb603a408380150aa6396404390a1030a033c00d909b2c05046605e8e45002a00c400d84ab095a172437e81ad1cb604646ee80ef0cf203f47248079213608541538295030a45c472641198232394401884ab0b4a172425680bd1c8a041c18185e31cbe088c0b990230326597c37e80bd1c8a0054b0c8e4d01ce1ccc08f8e631c8e15246f0430382323944b2f8031095a1bf425585a5205202f400a8e5d0bfe065418190231102586472687271cc2136cb0e4119835a396c01884ad0956008c01481190206435488d972e835b00c425686fd095602f4722801501d20f4c72f85e31cba10146ee83ed0606065426b8e511146408c0d690851102393403380050519101607782cb032239221f6c03109560f4c72f85e3017a0c0c811819511020db21e9c0e9006212b437e84ab0b4a172405e8e45002a041c111853b2192020c7068e471c9a047c073436dacbe56f20d6c029005e04641a3911113b625940d68e5a86c70accaa6800505090c0e05e8e45020e17242f1819502dd095615d91b71fb5046605e8e45020e00c408c834706920d147268e531c9e12ac25685c90dfa0db408dc8a111c5046605e8e45002a041c01880230052036c4ed932f01ba03fc72d8ddd1c92063410a816b2142408c04180011102391c033811f024213647e58e608133021405e8e45002a041c014802f0442026472881191c9a0d1c4ed8e5b0236444499780ff1bba39240c6811d214225940d6c5371cc6396439988b10605047605e81ac8237026472881191c9a0d1c05e8e45044202140298015005e14d42ac85530ab6031c44a8e5f1cb2398c48789790ee64d941e087a90dfa0a9208cc0bd1c8a08840428053002a0f4408d85350ab2156c0638e5f1cc6243c9b24099817a39141108053002a041c01880991c9a0f4408c85350ab2156c96c8e5f04aa398a04cc0991c8e048408f80bd1c8a0884029802f01ce047406c85350ab2156c15292d91cbe398c1e0825592224d9208ec0991c8e047c09080e721d9046e05e8e4504420054083803107a2046608c890d0889046685390cb02e6456c4714099817a3914110843d05ca014c0838031038e04640ea863304aa0474726825701323964817876f07da236c15a97230235026608380bd1c8a088408c81d5002a02143198255023a39341e880991cbe095c029803106c612cc2e490c926c613ac86e43638dfa0d8c73196d72d6509562ac85531cbe18dc72c411d810a005405e8e450442014c17281c7023a031c81192d912f200c401782551cc60f4c37e872d0e4e4a947308e590fb21dcc3d143d3817a39141108015020e00c425985c9078e432212ac3550e6603e208ec0bd006200bc29a811b255e1ccc1d293bd0965046e29a8e630a92150c72f8e5914e64a9440d9030823302f4722822105ca02140298015006222ac45690a7018e14d40758e4d023212b41aa853500625cbc25541198a6a02f472281070062008c014802f01b603e43998e630a7a396c95a86791c9212ac9df8ddc81f30a9425983c10b924d8a075c8af11c222ac865825707a20ba41b08284817b005408380310232046c08e8e47010602f407c80eb1cc60d2c1ab835106aa39447298e4f1c9a597c205805507a6095472b89b31cbe227c72c93670a82425a12ac0bd01d6398c1a58e5106aa393415883571ca60d44727919b017a03ac73183551c9a015408c8e4706ae394c1a88e4f0816095c1a58e512cbe03e406c8083002a041c01888cf2196430445490bd05da075429f876f04a90f4e05e80eb1cc60d5472683511c9e095c1a58e512cbe0d5c72980d90232391c08e811b002a1bf439487171cae398415a893b11aa0a1a075c0bd01d639441a48345068e394c7278e4d07a6233c20286fd078a238a202c3d3119e02f40758e51068e39341a48e53068a393c2028e57078a278a202c0bd01b243b21e9c1191c8e02f40758e510692394c1a28e4f08160d1c726825701f2036400a81070062430445482ed03aa1dbc3b982558c66144472c40eb817a03ac7268353237103ae05e80cd003603ac15382b31fed03ae07c80bd01b204647238083002a00c40758e5f0a9208b472b917b2cbe4eac727834f27ce394a116d65f0e1a4e02104c4db1cb903ae01880eb0a7a151c72d84571cad03ae02a965f01f202f408c8e470106047408d80150062225484280eb1ca603e408c8e47010602f406c803122d2395c38693e681d70364066834f1c9e095c47893751bba03ac72b40f9817a) (ReplayFast.packedGroup 6 0x1bf415283e924a220d4538411b8dfa39aa08cc1ad0232394404c8e5703a2398c386811b017a391411185d5002a041c0768e0d2191046e04c8e57017a391408383450692393c72983d1023628320e8c1191ca202f472282230132395c2ea80e71c8e0054083834b084e05b485290c903a206141e083d11c92394c07f844f03ae09120b6c0e71c8e00c40178085010e393c0b68e5883a30464728834b084e02f472282230132395c2ea8015020e0a3208cc0bd1c8a088c04c8e570baa0054083965f023237740778e49045a398c0e8828d831e42920e8c02f010a021c7278e5903a21e14798422dacbe02f472282230132395c2ea801503ab1c34b7680ea83a3039c723841b22e50466b2f811882db155c3c2830903ba144208cc0bd1c8a0054111893c81d747d4afa84a281cf03ac0e88e6301ce393405e8e4504360054014834b084e0464997893d1bb904660e88e63017a391410d80830132395c02980150a6a155c2ae8551112e396472f8e5b125a11bc2ea96c3093503ae05e8e4501ce39341e58e5101d6039c72680991cae02f472280230052046429a85391fea036c95a8ddd13ae392208cce510232394cb2f81d11cc602f4722821b0106026472b8015020e43242e485d50b9e397c72e855d10ba1ac434c411981d6597c0e88e6301ce393405e8e450436020c04c8e5700a6005401781d5111e279408c816d115224dc2e485d50b9e393c2008e5f1cba0f34184876f0f0a396423784f30c661a4c35996b283ab026472b80bd1c8a008c01485350a72036c72d80fd256a37749da8e4881d7597c0e88e6301ce393405e81c72322391410d80991cae0054083803101b20d5c1a88e531c9e0f4420580eb023207542a2853f0a7218cc72f8e591cb614443e1869b21a6169486741d181ce393405e8e450436020c04c8e570a8e07441168e5083a30a3406c80991cae039c726870d017a391410d8107068a0d247278e5304ae5ccc20583d12d5e17242e789e303a2397c72e88cf01d222a472d93c903a90a3604c8e5701ce393438680bd1c8a0a341e580ec851b02f472280e71c9a0f2c0e8c0991cae151c05e8e45043600540418053112a42140738e4d0e1a061eb79828c81db026472b80bd1c8a041c011802901ba03a406d8e5b0a9e152c72f81871cb1039e04c8e57017a39140838023005200bc07380ed01ba03a4b2f8e5b1ca20d1c88890d522520a9414f854b1cc6397c1e082d31cb23984380818681db03b405e8e4503a20d341a983471c9e394c72883c7023107460e88e63010602f4722821b002a014c0e380e701da031c81180991cae041c01782a5053e0f041d28735219228340918e5b0b92173c72f85a91cba153c357869283a3020c05e8e450436005402981c701ce03b406390232322026472b8107005e0d5415283c1074a283472f855d199221741f440ed8132395c01180290a8e151429c8e631cbe396c1aa95b122524552073c1c70132395c05e8023005200bc076835303a2039c7288303053a0f041d281230b52169420685350a8e151406d8e631cbe2174937440d817a391410d8083002a041c85090b1031e593a181c0e71ca2071c076835303a202f4722821b0106026472b8053002a0c0c73185df0a8e37744c38e4b10f6064cb0843038606396c0e380ed06a6074405e8e450436020c04c8e5700a60054083802300521c842a895b11cc2036c724872b01fa21ec6ee889b130e06342a28e0f10ba397a181c297038e03b41a981d10dfa02f4722821b0106026472b8053002a14e439a88971cc624b43908e61097e4aa48848e5e81cf071c076835303a202f4722821b0106026472b8015005e039c72d830321be1cd41688e4b1cc600446ee4303810602f4722821b002a071c076835303a2014c04c8e5701ce396c29c80c72046041c1e097251676428450685cf1c92061472f8e5d01fe0b2e359824c81cf071c0768353013202f401180290206435407382d321e9074637e80991cae02f47228107004600a401780dd01d2597c21380db1cb63944073854f0a960b4c86f8e5f1cb20f040c340ed817a071c8c8802f01da39840e8965f059507460768e61017a071c8c8802f03a20b2e72882d321be0e941f441d1817a391437e8e5301da39843908e63023a014c04c8e570a8e086c00a8083112a25e408c8e4f02da10042068b4c82db026472b80bd1c8a020c10d8107002a43242e78e5d0baa397c850818500a6223c454845f03a239240f490f68233026472b80bd1c8a020c10d8107002a43242e78e5d0baa397c850818500a6223c454919303d2117c87b8e4881db394c0e380991cae02f401180290e86039c1aa80ed0a6a14e406d8e5b256a040c72491731ca103b605e8099038e1d0c0738355084e1bf4722821b0106395c0298015020e008c0148895112e261c0638911125a21ec811811d141a397c2ae80db0e5612fc24e846f1cb247b42228e4f08021e145a640e7a322399c39b88190245026608c8099023a394a04cc0bd1c8a014c076830302da39340738e47043600540418099112a25e43938e610e66398c37e96b50f4d026604c830302da393414a80230052037407480db0413153472d40e7823e048407341ad817a0f2c7224099823202f472281ad02320f0401790df2c0a0a747288e4f06a6597c729843f013105b605e8e450796))) (q (q (ReplayFast.packedGroup 6 0x8548ed8ddd265e03ec2aa80751cb2061404390a4830f05cc05f8e4d01de074a0b9c0c701da397c01180e71c8e0474728913b1cb6026472b80bf1c9a1c3408c8063017a391400a80eb042a392407783e0823b026472b80bf1c9a1c340768e5f018e046403180bd1c8a005401180292dda03ac10a8e4901de478c6ee96eb1cb5031e03180bf1c9a026472b80bd1c8a005408e80c71cc61c340078e5306920d3c7288e4f2dda42fc46b892d1121047606c8063017e39340768e5f0132395c05e8e45020e02d4074965f1cb63944202834b068a05cc7318e4f11461c34b9c40c780c602fc72680bd1c8a0054083835706a2394c727822107a2449a031c0bf1c9a03b472f80991cae02f472285c90b9e397403180e92cbe046472d8e5101b21abc202834b068a1a4c7318e4f0e1a238c9cc811c80c7026472b80bd1c8a173c72e85c9017e39340768e5f01ce391c00a80230052018c10a82211c92394c07783031bba398c06391e31cb65b0c15b9422818f1acc06680d90d2607641254063817a391405f8e4d0796018c72980991cae02f472285cf1cba17240768e5f002a041c0e8822d1cc605b418195fd2141018e04c8e57017a39142e480bf1c9a014c00a810707a207441168e6302da42f444790a12196061c24c96a1030a02fc72680bd1c8a014c083801b054e0a044368063018d061e05e8e45002a014c85e90cb017e061c726422d83a202fc72680991cae02f47228053002a1c3411690bd2196061a116c0991cae02fc726870d0f2603b472f80e71c8e00c40118029010a021c5438e4f1cb21554323851101b649bc3c38c3483a302fc72680ed1cbe039c72380991cae00c406c81d1010a021c7278e5906a2191c2888e630d361e1c3868c35150d07460e88e51019a02fc72680bd1c8a014c00a8107003642f485090cb030a08b473183511c9e447c15382b300ea3772116c0991cae005438696ed0515074605f8e4d0132395c05e8e4500a600541a583451cc6393c38680852106238a0b3c185018f01ec6ee40bf817e0d1c72883531ca6031cb59411d81ce391c04c8e570c66191c4f48e58818f02fc1a68e4f010a00541a38e512cbe02f4722805306a6394c1108897117e0d5473180d901da397c0738e470132395c06385c90b9e3974359822d0d26396431989e8818f03bc6ee80bf068e3944b2f80bd1c8a0d4c7298221069a393c04280cd01da397c00a8107214a06141658194817f03b472f80e71c8e048408f80bd1c8a00540838023005200bc08c80c7023a398c05f816d0aba0a9406d83c121920884729885d2266109c937411d818e04740768e5f0232026472b80bd1c8a041c01781d11bba476c2608e4902ce1bf42508929125a408c44283cd053a0f040c9816e879b026472b84c1017a391415381ad832601b20b3c1d11bba026472b8023005200bc14f82a72d960b4c80692c4818f04740768e5f0232039c72380991cae02f47228015005e17242e78e5d035a059c0638e6303a237740c68e490d6608b472c808710e61cd437e829e818f02f472281ad02ce05a40768e5f0232039c7238121023e026472b8053002a041c01780bf02da157415280c72046332442e883507d106b608e80ed1cbe04640738e470242047c05e8e45002a041c01781ad1bba03bc724821503a2398c05f816d054a0f0485041d181ce391c09080991cae00c400d8023005200bc53c829d053e54cc38d8e610f3e267472841ad8132395c05e8e450b9e39742e4811d01da397c08c80e71c8e0054083802f03a206b410a82211c92394c359822d1cb20c0c1e680cf081a1a54213c1dd08a5103673180ed1cbe1acc08e80e71c8e048408f80991cae02f4017885b103e103414f96cb049a0b4c462440d9cc6026472b846f023a03b472f8119005e1bf438d8e611c1226746758e50879b172404c8e57017a39142e78e5d0606398c0738e470242047c0118029005e4b1496b8e512d96216c4ce829f103e1c6c73043038aba217496b422d8aaa59aa0e8c0991cae13040768e5f01ce391c01880870002396403385550c8e142444286930a26253c34e8570835b014c85088970cea0f044968007054a1bf44ea411d81da397c08c80e71c8e026472b80bd1c8a00540838023005200bc72d91e30a9e392406d821501fa37740c6811d0b92173c72e86af0d26191c72c808723f619d208ec0991cae0054b5e89268233008c01480dd01d2036c2a78e5a81db039c7238121023e026472b80bd1c8a00bc2ea81191c9a04741a980ed07820a9414e80bf054e398c0d6965f1ca20b4c1688e4b1cc2377401e8193201506b60738e47023a03b41e0802f023239341a982a50242047c05f928d1c9e021473186fd053a02f472282230132395c2ea8053002a041c01190a5112e1cd44968e5b13c239640c790ab1c9103b608c8e4d023a0d4c05e8e450446026472b85d501ce391c090811f002a041c0178a0d114a24b407690c9010a021c0068e4f1cb2128c20d86fd169a0a943c383df103d03b604c8e57005e597c21380ed1ca20744731411d8232393404c8e57004600a40178e53023a06b406e80e92cbe396c72890d5068e398c07681d18e021bf473082d3053d06b672980991cae041c05e8e45023a2834452892d214e046472682230baa039c723811f00a6005401790c9149a003472784a3069a) (ReplayFast.packedGroup 6 0x4607f8e49033e392c01e80ff1c92040c72d806101ba00541658eeb1f9e0a9c16980111c9e01947308e63221e221426c8b631c8a253c4f5833ba38e397a165ce4b007a03fc72481031cb6014406e80cd2e560b2c1618e6100ca0b4c43f829f25c25cb47278a4d221e5aa2165c0ff1c920b2c37f8e44859703740818e5b09b2392c163806d10f6226c07f8e490782443c84e8e4f1c8e1174970825d1ca60de494542bb849e43bc72742b19c96033c0668e5105621f34a0890b88563394472580dd019e1f542bb85730d3e144c72f850b08f242e214ec03d01ba4f7c0348e49057e03fc728428d802a17242e78e4507ba060a140c2b30666597c00a887f219601b41b18185032a09e61e0817a8483157c15983332cbe014437e96d9236e39644c391190a7a398438f8e62845b395401f84d705660fb48ab913e83a73914110910c83a322144a7887b123a14dc72a92b9007e455c23690ff09de1f54ae98e6283833ad47264191807a0cdcb2f942300d2393443d805d11b20cdc94e94231c9e29b4726416786aa1c849a9412182ce39842af812102db4ad48aa41219ca21fac2a881912daa05b406d808d1c9e0704726872102421f320e0c2b11cba5b54b2f87eb0aa2074484c887b08ca392407781c083a342fc88f86fd07961f347228121233107066ee81a500da06f62688e5483231fac2a8858b1ca21af4b5c4187a0fe37720b3ce610fd6154408181670dfa0a8c390871f1bba393472b858b030e1aec72e4187898a395401f846b034a0adc52b806b1c8a21ec02d892300ea026424e41679cc2154408187eb02ce1aec2c5417385a64d4a0b3ce6102ce05b602c805b1bba07040ca89fc82cf1fac8eb8075024345043b240b980b6039472480612cbe39440748e5b017203746f3811d21aa276c8948e631cae397c05b82cf23f6402a05bc0150b92172c0be81af1cb902d66f3965f1ca203a472d8061023a276c72b84c7017202dc7229393016a175472f912900ba0b3c7268707079645bc14540b5a72639146f3965f1ca203a472d8061023a276c72b84c7017202d405b81211cbe44a42a7805d1c9a18d4383971b2e321272090d3931c8a379cb2f8e5101d2396c030811d13b6395c26380b902420464954805d0e0e3932090c4c7125224b481188852776000cb80411d9bba597c728834b068e0d147318e4d1c9e1c0c15d90bf11ae24b408e8e572da202f208ecddd2cbe39441a38e4d05760d2c7318703068a393c85f909910f6235c4d088d312ea243c47f83491ca60394724811d023e06140d78e5d078a136c1ff875900d609e4725411f802a05f40bd85c90bea0f0472f936513ce23442008633017d0476722965f1ca20d1c72682bb0696398c38183451c9e42fc84c887b11a6408c1a48e530326473c0019614820f1d0c08382de823303740748e5b1bce597c72890d51cc6276c06d8e570a9602f42378e58820f379cb2f8e5101d2396c06e82a700ba0d1c168911121aa276c7258ddd0a96398c72b803d01ca39642638e4908de02f4496888500d6503c0d28e4522263972073c0511f9e393c7258085067600f483e40c781ce031c72740e7914e226c2a1879309c602340838e5105a6581497083c107ba477c0738e4501ba4ab2083c25d011a021c1ad965f01ce3f3c1ee93d51c8a261c10d8e4701db0cb494540e786a6017449180870dfa1c9c38d87251cae015c23784a3130e12742e4952b1c8a278410a8e5f1c925b0c8f18e5a818f23643b980c7253a392a063c5430ee624d472880c70dfa1ea2063c2d306a623647758a851c960f741858e45221e0e0205fd0771c8d02f6263929a80eb040c86a40639bba02e406180c500ea0264031834b2251026600a802b003200b40478de71cb2398429f8e570e3e4dba03ac05d12cd018e7248e5122e639246ee80631c9a14d4011816310ba01d434c940b01324f7472c853f1cae178c72e81bd24ca346a04cc53510ba1a642e4818d01724a8c4ec902311025b1a03ace491bba06340b185350d5e0f248fe8e5d037a45b439987310e42395c752853f0b9e2aec72c96330c01018e05c80c3018a24f2011c35506ae39349da8e52802b00a40118031017a391404c8e5701ce391c08f8121002a14d42a385450a7e14e47318e5f1cb2396c32385110a121e0440f88571ff24f7472486af079239741aa834b06ae06447268e511ca617cc9da8ddc802b039c72380bd1c8a00540838023005203b472f8063018e01d4731816d0aba036c05f8e5b256a44ec07e8e491ca237740c693c4817f031c0768e5f00ea398c0b6811900c602f47228015020e02fc7248215051902fe08e80c700ea398c0b680ed1cbe046403180bf1c9a026472b80bd1c8a014c00a8023005203bcad596c31bba39448b28167125624b4842888506c6059403641678132395c05f8e4d2d8600a401180751cc603b472f95ab1ca204740778ddd1c2e1bf405e8e45002a014c03180c7023205b48b2855d01b6039c723803114b6126c72c80130c8e0904284411d80ea398c05f8e4d01da397c0118029054e047472480ef2b5637741598e50823b031c03a8e6302da03b472f811900c6026472b80bd1c8a0054083801b042a476c0b390a480eb03b472f80c70232018c0738e470132395c05e8e45002a041c00d802300520474728913b1cb605cc15381871c92)) (q (ReplayFast.packedGroup 6 0x4e8cb4584cb19690a8e0d180531cc2153472d87d70546015415792991c990a8e0778e490ab2397c2a68e5b0d4601541518b9f10ca2e62151c5531cb2153472d805500a63984b45852d25724e8c5c541a380a639840d195f90346014c7308de701f644441578e4c8347014c7308de7034639344bb8e5101f644420d1c0ef1c92068c72f82a31ca643a40d18e5f01de392410c854900a639846f393f500b203ec88d8e4f217e4eac46988d701d225d44898e5b0f4e57cc3ea87730b16396434e91452dc90a8e2a480531cc2379c0778e49205639441a4932e8347014c7308de727ea03bc72481a30186085c1098e531c8e5ad4b7041a39242014c7308de727ea016407d911b265e393c1a48e53078a42fc469890f119e24dc00a88d1088a391c20090770c66191c72c85432dea21c202ac0531cc2379c0778e4912ee394402a80e91cb6068c15189da834725dc72880531cc2379c0778e4903464cbc151c3490c39068e72b82a712ee394472582d11c9a014c7308de700b201540748e5b00ea398c381937711ae24b400a854b0a9e396472f92d313c2172472284c302f901564bb8e511c960b44726825101f60a9c0298e611bce03bc7248059002a068c997853500aa030466f8341067e396c7318e5327d20ae42ae914d1cae396472f84bf08de1a8c24e8929125625d4842828907824d3c33e405580a639846f389771ca2068c997853505a2393415380ef1c92016402a8e6300ea4fa42ae8e5b1cae397c25f8707043257da02ac0531cc2379c4bb8e5103464cbc29a82d11c9a015472582a701de3924381937721960a8c85e82191cbe57ac2ac96211cb90a8e7308e4d0e061e4c0438a871cb2154c39d41a392ee39441688e4d054e014c73080ef1c920cbc1a58349068a398c7298e4f0e06085c9d5853d0a924de472d81a31cbd0a862a880db03830d5c8b9407d8bd605f202bc3330a7212fc3839707129a42ec865917680a703bc724805305ae5afa029c92101de39248d181c11cb603a41b68e45042a014c07d82a11cc614f403c807d031e392c00f81bf00ae395cb868e4d07960d0428a940c80af070472d836d1c8a125402b82ab09850a860e08e5b01de39249f482b91cae1e5c72c41c185461d0c0908e6306da39140778e4901fa063c2f98e5f0a92392c10a805300b2597c84382a103820b5472683cb281a15d48658e532dde42f20e0c7430242398c1b68e4501de392407e818f00f2007c7f9970d03810a86843965f0e860484731836d1c8a03bc724818f0be6397c2a482151cae0e042ea801d274e3954978846b1c9a128c16a86fd1e0e0f04150436d81de39241b68e5b08ca0a8e72882d705461fe43b543818e8604847318e4b01fa426c03c82a705aa130a0d1c5f3034639721b6c38101de39241b682191cbe17d472b8797142639621b6c38112ee394416b80fb23460db415c83cd1cc6397c2f385550bea39749c58e4a86db0e040778e491cb21e5c72b85eb06da39721e6c66912ee394472a80ef05ae0c942af8381079a17ac2398e5d0d865c342648b7d2d7639321e6c53b1caa0c941c085c91cae12d4235941d09350ae62ab82b8870303bc00a817d036239741c083cd1cae396c19284bd07a6397c36185cb198d0f4e00a818302fa0f3472d80ef0702395c72487971cb20f4c4bb8e510eae393472a80fb011e03a4b8a87b70aaa0d34b5d932f065e47d21e9ce490432084c4a58e5e879b0e0400a8183036239743a181211cc6392c3ab9354870306c472e80ef1c9240541b68e5b1e2611941518e5086db39642af89771ca20b5c07d8e550a5a4ae4b87971e864b03bc72480150d461a948c18e5e80f7077c723405780f606c4722805721760c94490434d8a7212d48a943258a7203ec5ea8e551c960f0425a846b0556247c24e405780f606c47228a7901de39243cb8e59011e015c1a689771ca24cbc07d8bd525321bf419285b11ca501ee53c80ef1c921e5c72c8539271201f403d836d1ca203340678e55003a007c49590bb066e1f6c25a829f12f2253487f86fd2db50db629c807d00f6033472a801d096a11ac14f86fd09390aa672b8e4d1c960aa473196eb2d890aa6199835b0aae39642ae8e5f2d86021c074853501b20aa46ee803d259a41ec165c2191c91093e1ad8e630aae39642ae8e5f2d8611bc043824f00ae03a429a80151b1a363c13f825d1c96393c198830d059623bc44a90bd17661f7447090bb253a126c24e8775269e174c2e885d523de391420392928597036416391d4858339443ee965f0ab6154c7318e59059609747258e4f05824aca165c5531cb2156472f855b1cc60a9416396c502e713640b942c784460894b54417380a2021c19b8535257228220b8ce4b007a05c42ad85531cc639640b98e6109b20b1c0e8c7d722ae39520b9c2d304c2582207cc55901f20d1c0b8c01100c205cc8da40f9a522397426b855900a239440e884b30b9217d42f68e45032a0db443d888510fe226c4a782cb054e0d3415280f90782391c0b880c30442394c1f683d31ca90d360748353069a0d547298e4f1cc6088404295e285970a8414f83c106a605c41108e5283a34a4472e84d701d200cc23484731caa396429b81d1054e4b8493c8e4f1cc61f6cb5241d19caa00fc2398e592522397426b855901d201a48ab87db1cc60d540e84061a222) (ReplayFast.packedGroup 6 0x396c728805700be01540298ddd00fa21ec84c96ad26ee393c731855b223501f60298ddd007a03a400a970321e6135c0c2819300fa3972034ce5100ae017c02a80251cc2014c6ee81210ff21534731911b0b16393c19e80691c9a095c05b82a7050e392c84c803d10f64f8405ec6c11c9102de0128e6100ae15340348e4d00be446c72782570ff20484731805507120e0c1a4830b1ca602dc46788d3218225d44ad82e91cb2391c80a85c924ea398c38c964d254a5b8c31989e71cbd02de02980d71bb901a616983470e4e4d4a02bc0251cc2015c3fc80691c9a0b4cb0040699cae014c6ee8e550976395c01280571caa11ac0908e632d76577c725405780d2395c0128e6100a6377472d80e9098202f4727808d2222393405b8056817b0b9405e8e591cae014c6ee8e5b098201a40128e61020e393416993d702ce44443c88a511cc5041e02a80531bba440c495908501af0adc85f40bd9cae396c29c80531bba1304074806900aa023c8888e4d017a015c06b8e4e80af01540298ddd068a446c1c4805b054e391472583cb00ad035e19c9704817b01a404791111c9a396c72b80251cc2014c6ee80b78fda398c1a082b700a6377407496e880d3395c02a802500d2036405e8e6080d3036406b80d31cc2014c6ee82a705a6392c726803d00d2398c9bb88d7213224b443d93e11c9201ac72d91290a96397c72c89e125a602dc722406b89825c0a034c0531bba00f400a81210aba396c72f80e923ca13049a783c100ad01560128e6100a6377400a8d8d1b1e0154726806b054e392c01e81191cae1c34387870b1cc604843f691cd1cb60c2c07484c10a720bac03497031cbe21ec43e89232132247446495bf2596394c1d7811f0aae3964043846f14b621a42e885d5269e226440883c11352043c88f8106823f1c34731834b10a64e1208cc0251cc21bf408c8e5b258249d4298411980a637740358e4b007a0a9c08c85350aa6156c72c8e631caa04762af84cd0a32455c23697030f2a21ec48e84ee8233014c6ee806b1c9600f402a8e4d054e1bf472a84cd2e0621ec84c95bf1ca60d240304107aa2a18dc27940f1830a01f603e8e4480d7015472686fd004a39845b28e630e1a395c93a806b1cb614c4960406b804a39840358345017b1fdc1c440b9ac5e392205ac4d70d3e4694b81406b81d200947308b651cc60154726870d1cae1bf493a8e5900a637747278e550ee6157c2a1803f099a146423680f12d4a1b8c3b44069855a094401e970304fa232c441406180be036c01684ac80ab1bf40128e6105a60d1c97080551cb61fe4195838480ab1bf40128e6105a64b8472780551cc60d1c9a980691cae014c6ee93d709822de472f85550f1e39643b980531bba392c16982c3170501561699178804b014c6ee8de7004a1bf4b8480551c9a01740308e4b00d2395c3808e6300ea068a034c34700a637740b8820880ab00946f387030e0e398c72b834b29f5009601280531bba017c72b84c7149e009402f805d00b61d0c51c877f00a9015eb34803d21150156012805f00ba014c6ee8e57098e393402d89f71c8900960298ddd059e015c7318de70e86014c6ee8069004a393439d83410232446c06d8e4f023a0d2485f8e5311a64264487897510f601540368185023e39140ca822107a24de412a405580a643846ee402580d2015c7318de700a6377400a91110a6a009472b84c70172396c2a5854f16de396472f846f017a24b444280551c9600f40e0806b016a03960c2817a80ab014c6ee846f017a24b44428087098e0d1c14b82c700aa0f5403580e5030a0f8a05cc0e90382392a012c3471bce00544ed8553094a396c72c80b9006e406c14c80248173014c6ee83471bce276c72d84d903a101a66f380531bba01a47268061068e392c05c81c11cae276c0b88e5a8173014c6ee8015016a02e40c2965102fa069441d8e5d0bc2041c839829e8383014c6ee803d23d239642a581a38476396a034c0571cc6379c02981192236036c727811d217e426443d80531bba43840298ddd23f601a208cc3411bce014c6ee80d90a6a04640d18e5713b6396c3eb96f30d15068e263886a8233014c6ee8015016a046405c892b030a42148ba817a80af379c0298ddd00ea0d2c72d80db0aae39642ad8e57220624b444284d901d22da202ac05323f63772029c05900a639846f381a31cc6015c91589771ca20d2c02a87b301b503bea958e5280af0a8c72b80531cc2379c0778e49065e393438381c1019a033c06e80fb01fa18d47288e5b00ae0ccc29c84bf064a3b54afb41c18546395c0298e61065e393438381a31cc6379c0778e4900b20a840e08e5100ea0d2c15c8e5b01b6396429c84bf0aba11bc72f849d1ffe27aa0e0ce4d0546068c73180531cc2379c02c82b50382036c2a882a91cb507060d18e6301de070472442a180a639840d18e631bce03bc72480590faa015472887dd0542396a02ac1a31cc601541a58388865f068c50f8e62855f413c72242a38346398c9f489208347392c0298e6103461c0472b87031c9a1bf402a82a3019a2d9c14f42a380a6398402a81a30dfa1c0472b870305463932155c30d06e10a8e03c92992d4d068e0298e610346395c72a84b900aa014c7308e4b2d160b145bf93a31701068e0298e61034615342a98e5b1cb20a8c72a852d2572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940018e4d0666014c6ee82b32cbe03c49d580e508a903c601280031c9a0cccb2f800f1cb2021c0298ddd00a2008c02b8e5705665b7437e8f13037a395472e803f0bd641f47228185031a430c72440e5804600940018e4d0666014c6ee82b32cbe014400a90211fb600141e083d120fa039472240699ca615341108225042e391472f8e490bea401435b914a801f015c72b92750dfa000c02b8e5700be42b4012835b1cc601a41ac8e5308e6023c2a680231c9a0ccc0298ddd0566597c00a9015205217240078e450be217ac2fa92dd1cba397c42f8035044a00dc0788e6109b65a8a078c0691ca6015c72b901500460094b2f80031c9a0ccc2e4800f1c8a17d472f82250bd63974239854d00a637741598051013241f4add8a1912ea441a04cc053034a3772034c0571cae11cc2a6802300be014c6ee802500063934159965f254e393c7f992750dfa42fcb9a8e55213200fc43d954d09a239742f596471c8a088c72f402380ae395c04c80231cc6150c89f402380ae395c02f80991cc6150c72c8535004a000c72683332cbe014c6ee82b300d2008c0e98e53254e5cbc80a409981e2397c01280031c9a0cccb2f80531bba0acc034802303a6394c02b8e5700be026480840f1804a000c72683332cbe014c6ee82b300d2008c0e98e5300ae395c02f853b0a92150472d8e631cb20d5c856402380d2391429a80571cae017c01280531bba4de473180f11cbe14ec2a08e5b1cb242b493a80230f6a44f472440f1a6f2398c0348e450186015c72b80252cbe014c2f18e5501e2396c03196d7258503c60298ddd007e030c02b8e57004a000c72682b30a6e1334b818e5910f60904afd406980ae395c02f80531bba00940018e4d05660054034817b02fa0f042fa8e5f0a7615242a08e5b1cc6396409090ad06a2393c88f909910f601f68f08e5480d3015c72b805f00a6377401280031c9a0accb2f8015030a12c40c185eb0bea397472f853b0a92150472d8e631cb2048404c90ad09b658748a3835110f6394c8d38e4e80af005402b80c300d201f42e4817d0962060a074c3c1002a06140b293e280af015c72d80531bba0094b2f80031c9a0ccc15980b72d7a21aa06bd1ad1c95031e0d7817c816f1c3405b407d80d2016c063853f00fa3962063c0571cb600940018e4d0666014c6ee82b32cbe03ac0ea80b78e0e0484731407d80ae396c0298ddd215a5af402b8e5b004a000c726833300a63774159965f2846398c09083510e0e393c85f88d7213224b443d849f000e5532034c02500063934029818680af125401280031c9a0ccc0298ddd0566597cb7582a9098214e4731886b0dfa1c1c73080571c9e02341a880db00b6391403489ed00a2261c85e907b22ca21ec865800500da05a41424069844201f47294057800639340298ddd004a0acc19985392cbe130443587071cc21bf4b758e63092a0aa400a825700ae394c1ab806900fa39148cc808b011e391c72c821f042611bc72f8e4910ba43aca9e82810ede237449c82ed039e13ca03ec2231cbe1fa48b640698006393412b80850a72014c6ee84c1004a0ccc159965f00a200544c390bd22ca21ec86585c900da0a140c2816900d1015e0018e4d04ae021429c80531bba130401283330566597c028801500ae261c85e916510f6432c2e4806d050a06141e8806982fa391202bc53900a6377426080250006393419982b32cbe00541108e4500ae0a1446b909910f655340368007030a05f42e491ba80af000c1e28e4c80ab42ec1a6400380060d4c729845b0049000e02e802500a637740018e5b215a396402b8e570592015202bc0031cb601742a680db005a379c7308727236101560018e5b00ba009402a8e5f0a9e29b406d8e4f1bce0484731877300ae379c0908e630a9e00940298ddd0b1611c40c88e4a80af393cb2f87d52386392a02ac0031cb600940298ddd002a015426384c5024239747318057058e08641118e491c8a06bc0bd4057866e597c0298ddd00a247cc43d8e4b2c220614861938680ab14fc04380031cb60174012965f00a6377402a8e610242398c19b96dd00a6377400a82c7044a088c7298e45018e05ec43d818500d90156012965f00a637746f380db0aa2398c38087d92d92267c3ad400380ba00941ad80531bba01547308de7059a136406d80570582395c4ce8e63049e15742ab82a51cbe39641e082c7185617543228a5b000624b4442806a80af014c6ee8e6109b200943ee82cd0abe0d6c00a80571cae1ccc2ac85530952398c3fe8e5f1cb22e1414b818300fa05ca02bc6fd0a6a014c6ee84d9004a1f74b2f899d1cc615742ab8e5f1cb2440c85d892d129a2214b8389eb2c3a1a7472481850499015601280551cae015c37e87211cc6014cb678ddc80af015472b802506b6014c6ee8e4b007a0afc035888311e65aac02b829f049e4d4a02bc0551cae00941ad8e4b00a6377415f803d00d6220c47996ab1cc6597c54587d500c2015c727406186620aaa02bc05d004a0d6c0298ddd14da5afc9668e4880ab0094b2f80531bba014400a872701f2392c72f803d057e14ec02a8e6304c20cdc3ed82a5016a0f041638e5d24ea396404390b101e241f202ac7270ab60182012c0531bba39440128e6100ae01a472d80551c9a0d1c393817080fb088c722405580a6377415b8e4b00d2) (q (ReplayFast.packedGroup 6 0x20dc0078e5d0bd6178472b90730982004c86f962f054e01b2009c003000e03fc724800d0dfe3932007c00300a63774003887b0206396c26b829d1c95003643d80531bba0adc001800701fe39240818e5b000a03740298ddd001a39742f58e570982067c036400d89ae06840364007800a001c72b85eb1cba014c6ee800f09ae003472d400f800a001c72b85f51cbe17ac72e80531bba39440078e4d00060374140894d001a396c29d869f0ae215dcb8392b90fb65adc730400d9ca2000c08096b8800f39440078e4d0666014c6ee82b3000a1724003887b12464264012800d016e0a1c009849e801b003472e80050b92001c43d8923004a296c72c8e51001e393419980531bba000c06e82b32846398c442894f11b2396c29c8e1709361bf423482b0801b0094003887b2132248c728800f1c9a0ccc0298ddd056600142e48003002a179c72f8545001a126c05b8013020a0a140d78278804b001c43d8e51001e393419980050b92014c6ee84c1098a396c72e80b70bce003472f400780a63774728800f1c9a0acc00180dd002a001c0bd818500da13040b6400780a63774728800f1c9a0acc00285c9000603741e080071cbe179c72e84c5013201b2003c33300a6377415980030a8a009410c8e49256a5b0c0358363000e46ec46b4025800603740298ddd00a203ac05b8e5b09824594000806a801f3944007801517da05ea007ce51000a000c06e80cd019603240298ddd002a05dc0128e570bd617c42fc85f51cba41cc9b48e5f054a4abc15384a70e4e398c01a8e610a9200dc3ec80b5001d00960c28e51000603740298ddd004a21ecb634025924600140bb81851ca217240298ddd004a397c2a28057066e0cc473197271c9d015e0298ddd1ca20b2446c8003019a015c729800d0dfa3f3c15282bb1c9500362a28923000603740298ddd00a2128425184c1001a4ad4165898680af1514491800301ba014c6ee8051044a261c08d80e6804b00142e48003019a014c00a85ef0bee471c83992b52d860a9429c86fd0941001600a8183004a39440028bed1c9900160128e51000a395c00a818302fa12c40c283c10006037406780531bba014413f82b30666015c38680b71cc6396c08284c10486031c11e806d050221ec84c8259050a1a64005885d106a42f47298f57043a01ea02bc0251ca20ccc0298ddd056600540c1817d0782000c145909910f658a2012c0051cae00540c1817d096206141e0800301ba014c6ee81031cb613040118e5307ba393415b806d10f6426412c8e9b0006033c066870d1cc621749c24023ae3a000a002c015030605f425881850006014c6ee8005018e008c08296f92e25008e00a817d030a060c00180dd019e032c0298ddd02060f6c7288ff31e26357c19a86db107203bc7264005802a05f40018053000a003e95a81c4800b00540be800300a600140078e50800b001473180531bba397426b855f002a060c0be84b1030a000c06e80cf06b6041412182c900da22144a780230d3e397c34c885d2371008eb838e611caa1c7cafd9546800b39740118e51066e0012011c053002a05f4001800f81fe0712002c0531bba135c2af8015030605f4258818500060374067835b0fb6041412182c9225601b434f887b1cbe24d434c883508b61e9c72986fd07b252a2001c0531bba005401280571cae003c72d8087000615642ad8e5f1cc608641118e491c8a001401180c71cba135c34f912a8047021c02b8e570006156472f82231c8a12a405f4005810e015c72b80030ab2397c1118e4500a6377400a8185034a05f42f58e5c8007015c72b80531bba000c7268087000a39141108e5300be4a9c727807d10f642645484005817a003c72d802300ae395c02f80250006393419980531bba0acc00a8183078201f443d9099223e0a141458e4f000a1bf404695fb01b6396472a8351023a398a03ec00f1cb6014c6ee802500063934159807c817b014c6ee802500063934159800f1cb6015c72b805f017a394c9538e4f01ca1bf485f909910f601f2072c0bd1ca6021c0078e5b00ae395c0298ddd004a000c72680bf1c8a088c72f85e3045a397205fc00f1cb6008c02b8e5700063934012965f00a637742f585f51cba397c26b869f24ea0a0472c894d257215c205ec08700ae395c1108225055d021e0078e5b0046015c72b805f004a000c726833300a63774159965f017a393c72a803f099a01a483d887b010e002c84c8e59050a154c95383c51ca502f60078e5b004600940018e4d0666014c6ee82b32cbe014404290bd10fe01f672a8069807e1334b81400f8046015c72b805f004a000c726833300a63774b2f80510a9a003c0908de701b60d44727808500d242f443f807c80d3003c02b8e5700be15340908de701b60d5c034400f80ae395c2a6805f00a6377401280031c9a0accb2f80e500d24a9c7278e55007e003c49c887f21960194074911e801f015c72b854d017e1bf425684691e26003c72c8e6300be039403492a71c9e1dcc01184ef0a26459c0838e5f043202f2083c5f50d6e4e5a078c2151c9102fe0078e591cc6015c72b854d00be039403492a71c9e1dcc0018e4d04ae008c012833300a637741598015217e233c46b90c1126e244c17687a308021f542c3851309e218cc0e780be81cb003c72c808700ae395c2a6802300be) (ReplayFast.packedGroup 6 0x3dc0554013907e208ca5b40119036204c1f3400f8f2a1b2c472400d801a3d1c18a8f16801b0c641888f1480170d2c3f983868013338c9fd8cec800f1f243e885570f1d001604480a52afd000e27c91de800300147228007233a0034726800b000a39140298ddd001239240c680010006037406680151c9600f46f580651c9e21ec12e889b001e4a8cb9d4007801a39340028e4500a637740048e49031a000400180dd002a00447288105066e0cc419a80071cc6393c7298e5702420974263961d001e21ec87c8e46802300347268001000a391400180111c9e37ac72540118022394c0068e4d0016001472280531bba0024724818d0006037400a825d001e351472340118006040c72d800b000a39140298ddd001239240c68001018a030406e834323f6398c032887b2c4e4e52007d2c71d5a4a2a006c0090002005419f83391ca6393c0068e4704224b1a006c0051c8a0f2c001800b00a637740048e49031a03746a2400b80a650d2004c00300a6377407f8e512d9a000400180ff1ca20cd472983311c9e0cdc73183331c9a031406080051c8a014c6ee80071cae002443d97290b920a342ea8e5d0606397a004c003256a014c6ee80ff1ca2001c72b84c1000a391406e81ac800f000419a8e530662393c19b8e630666393406280c1000a391400180dd019e014c6ee87331fba0f5c1ef94a903261724b63972910f500060028e45000603740298ddd0002030c0118007001e4ad2003c00100a6004c0018105000e396472480091cae00147228ddd00163934006887b1136426480a92750b921bf4b8889d8800f001472280530a861504003400d8022003472a400b9c96001472280531bba06340098e510022000c06e80cd2c2221ec46c80251c9e117c0058e52804b220c479887b126a004c72880110002002472b800301ba3f3c7ee86fd0e4e398c73087d906e20c2c81a876f0f41008e0098e5100a65b346ee40138002030c0028e45000603740298ddd0206396c007c00f12cd004600080091cae030c0028e450006037406780cd0192014c6ee83c100223934009853d0a6e398c72c8473004603fc724818d211e18d4b91402380020f040088e4d002614ec72f855f0012395c06180051c8a000c06e80cb00a63774728810505665c5c84785e30329004e0028e450006014c6ee8e5b256a040c72489d71ca10046001800f14ee396a007c0091cae014c6ee853b0a7a397c731873301f100260028e450006014c29c85470a8a396c95a80079cc6018c72f400180a6377420480051c8a014c6ee8193000a391400480f10012004444188f310f623640028e450446397c10d8e47000e004c7268001001e394400192b51c96008c727825d01d9008e00180dd253a01843b787d50fb64a7c731400b84a643ba004c0070002002c0014001800a391400180dd019a014c6ee8085010602ec00080091c9e391c032841b10f6226c8ae816a8027001472296bb1c960944009887b21320f2c14240139c96014c6ee803d2d760014722800301ba064c03240118006001472282151c924ad406e80532b7a3772007c0051c8a000c07f8e49042a002e06e80531bba01441bf4007800a391400180dd00a63774729800b1ca203fc724818d000e39341e880d6800f001472280531bba000c0058e5101fe39240c680071ca60374725803d001e3f2403280092529003e0298ddd0006001472280ff1c9206340818e5b0442037402882a72c0a393c526887f2bc9002e0298ddd2d9a014c6ee91fb000a3914729822100a63774028800301ba002c859400d80a6377401f800c8017002c725400d800603740298ddd002a01a403292b50171002e72980531bba0014722819300a6377400480051c8a088400180dd078e002a003ce53000e3952005c16b211a5842003c007001200041e080051c8a088400180dd00a637740058e51020603fc72d8e49099a06345c880668017001c00480051c8a0884001800b256a5aca005c3c1000a39140298ddd0016226c0c9816a8017014c6ee887b059201a2003c0051c8a08840298ddd0782008c8588e50800b000c0298ddd000e03fc724819f00ae003484c8003000e040c72d800501ba033c06680531bba003c1e0883b0022393401282a706f2447c0098e4f0742002c1a0833f1cc6394c81d8449103e5bdc2f88e5680170044726800d2132003c1e08025054e447c7278003000e004c002883b00ae03fc72480dd00a6377402882850016261c7ab82130f3900960088e4d00a6377415b802480af000cb0d8006804b003c009800502ee41846f74013802239340069099001e0f044b88003000e03fc72481031cb600142e480dd00a6377472591ad27e6586c06083411ca6398ca94885d1cbe1a8c33e4011801e000c00380ff0e09003e00380050006014c6ee800f1c9a004441b8012801f00540bd8003000e03fc0028053001e00344918003000e03fc72481031cb600142e480dd00a6377400a84c10a724b4452d84a11cc6396437e87071cc258b47278339124e086419d4013802a05ec00689230006001c0818e5b000a172406680531bba004437e8e4b007a004c9b485f11cae586c95840138006014c6ee800700221bf40818e5b01fe00142e482a723ca003e0e285eb1cad0036001800701fe39240818e5b000a03740298ddd002a21ec0068e4d0022))) (q (q (ReplayFast.packedGroup 6 0x14d65698ccd0c3634fa290c81710361ce226ec60b2066579c26e451b8e8e1b1c769451985ee1b84ac641a183421d0228ac60f0b2a19ac87d44f38ed64682278c6c709120f32142c253050913be1188617116d13b641f884117e913ae0e6846a898f20840c144c390425442259c56b181d12c62c981cd1082004c91786a10231128e2b487e68943138c14f449f8da6207a24ec56b24e5126ea9d93a089331efc8ef44799ffa55143004353816e0d4c19c40df81a2114a01cc0df007104be3a78b5c825b11e4b29812f025a30b223ccacf154a04cc557447197fe0fec55a446f9aaa30fa235c43f2c1907d6734897f104612142b2861503461ab40fa933e88d308d4af44457961a0fec5524455973a0fe462344458b421a34943883323a217fa213cd73046a2d72206cdff1add10269a383ed8bce474493e42ad838e490212fcae707f6311a10bc817103a59820fec81b102e207496e8b4d1e621ce203cc621202a12ac2ac92211036524c1f682630f220e9c28d8817095e097ca4a83a3073a00740678ff30c0e0e3424a840d00f2280c15681fd19d233342048c5a83fb188480a8ff3292612bc25580cf0ab20fb41ce826307460e9c40d881704be5254910801d0f22146c20684950c0e01e41568a03071a16ac0c2842703fa085c67f8c5f081320b420442178aca3ef47ce866b090e35020fec2171a2235e433581fc884f188480a84159fe614a21f9c86118e10ab6501874310361e4491086251922358466c8d5b187210ac2948a612cb2340a03cd2210a521d743af8079055a319c1f98c38855b0ab46748ccd19da549c65c42ad8a360ab467f8d13183631f42b5882508560702156c565055a19ac585841517290ab62b28fbd1e4e38f47a282ad174510363a186210c4a354c6b78d3f19c230fc6348595104a20b42068d690a521d743af8d091ae62e6c03c84e91f8e10567a18f25055a38da206c62519c20e34364889913223b4c2948d088813165441f866b0bae257c4b489c91f9a1dc43ba8f60880b13a4a5343ed80be188425580d307c620742e243e38276052c01a41f9887207e21f0c65727710f7e32e8ea087bb12fcb4b43db89f65a021afc66506bd0f6633092008553040c15440bf906e02fa1ebc0fb17a9002e081800a87ab06a481643d38db258d21e8c6212c61062e41b95d88213062c08443cd9046271a1dbc82515f90e1641f942087031984290437f8866326a1b8c66519950c3e41e830e86db20944da43638cba30821afc43924310d6632b8c28869b0e8c61e433f88ea1712101c7890f1e156c8f340f381e6080a085c21b02150cee323901286732054a0b40b5816a382c26284bd096e38aa05ac0b5067213442648e3086733e5c26b8e28816b02d47cc43359026206c07c433390822a3a197c14d00cd0c96353905f0c750c361af879b0fc10c0e641922085db10f43c991f685d7197ca9742e986b6157c3f342cd8d8e015c3a2947301850b2e4e882c9a18a5832163c29904cd0b0e411922e8583517c21042bf906a51041d0844928d50aee32d81cd19ed0ae62258422856f15743e742b5a02a14a205ec82301790ace21a89cc856320843a386c7202e3b4a05ac0b51f610abe09985ba83f304cc33281f88557360c6c487951b0d0aa62a8968e854713fc150c78f0f1a2064428864a853f1eec8ef429d906a54fa146c821104632fa145c4ff2c8616a40ac804d26850a1e3c7878906a21f42142c08521a10a063008111292d09f63a6950284f30bfc1334261872210ac1db425d86a60a9212cc1cd085e08bc21f906d24265832013c4e9004e1dda12bc1cd2c19095636380c283ef25bc4b489dd12fe07dc354424f8d1a2c02126c84107262722120c68d269108ee3c987db264e217a116c68d0b4248f2112c65d0c2a1224a3d421795d635243108d2e8413014440c924883e312240d141d585ce34b202bc60900ad074e397878e83a35434661848719f1073e2f38180838b1b1c414881083831954307866b214506f641e8bf2835b10cc2148af68347208c6ce41a1a37a12aa0cac01d005e05620c8c0cd0489063610a88c2830f03cc058418390824e7a0b9c20d009a082a0b8c24b019a113a0b6c2e71fe1059e34386c30a9a180a0b2c14d2a821702090c77925fa103a08fc6f323421b546b8411d873255e4667411ba44e1be208cc42f247641b2087c04d2799041e02680ac81f346f425740f1871a0ef2077d26b077903b641b829720e253840bb957b103a206c2ff86012a52156425380db2a660d2403882d881d710fc7e8887908cd002600480e7a80a039c6bd40e998b60fc460740e78dc650145da40e580660c04183835127b503766cf86ec81af0be419540cb8ad21f7a063c5990b3a564a062c7b122fd030e24686ea81830e640a483bc817f1b6c2538736817b1994097922e81772fa45f0856917a502e6047855501b500360068e731cde0c3473840b7902a20741f440b59c16133471940998db21b4c3b240879b22364ca29407d8e8a1b1c3ef932b0dd501ee081900280db37ec6f8406b872210e413b841505ce3d7c0f883b680d321841fe40678c424932032c7950e961f7a031c793120d018631785c080af164424686630b65014e17c878e80a313fc3c7403f82aa0ef201ed67b0cca198468f40259faa1712011d4e329a6347a00ac5290a62) (ReplayFast.packedGroup 6 0x32e402a840318f2334c65d8cd719aa30dc331845988521bfa201c7650012338c662848d10a21e9a04cccb90132100c14f805508b231e46698cbb19ae33545e68c370cc610b437f4459853e19647f3828d00aa00243b28ce308b231dc6618cc1179610b44e789910e9250cc5bd827705b63014b1c955088b312343d38fe71e7e218c42688510b06585c34f8fad1f4a03641a286df095a3db47cd87db1e69100e65c829f0eca002402a845918f2334c65d8cd719aa30dc3318f7f1dca100c37f4459853e1d94004828d19c6196402a845918ee330c02a88630b0632f421485691f16116c93644598cb212347bf8f9f0f4e218c42885830f123e943628517018639fc4c88323139e11647b640998bca0b94146843d013201546588c750cb60734217927a8133199c146805510aa214c3c491df013200243e68c7919a632ec66a842f0f611f36004872f0f4d1ec661b965c8f4f3eac7cf86371dc917961a785e50602288413189488bcb0bdc21e82e5051a015443188530bca1e248ef881b0dbe00243d887a716422c9458f8b2716261ede246965c8f63179453e828d00aa303c4e890c522d631ea3d3c08d06fa0ef20e9c03b2492077491e84ff0836074c3c690110afe1e9604d852e8f470be491c80528f4300ecad8800b1b491e7e40e94828ee3554c3adc0f5070d0d0e1a1841b24911d5e2ae90e6868713fc028878d0db245b20abd23d2c6e20640ab405580aa33ba0abc4ff00a247143274055907a33a4912815710c61d6c1a1868d14c60152397ccc51416338a1a1c86302ae1d6c1a1860714c6168441994090f4249d432543438f4a21843ab834310c6055c3cf87a3029218c21a1c86302ae1d6c1a186071a36298c2d088330d1a4a1c12794090c9611cc2a984ad0f76592c946885e86871d6c397868d00ab21840ab88630c4e1d6c41e87a30dfa1b643dd8dfd1bae160c6e28dd10a7a1dc46e0834323be1ea480a89b100aa372a397c72f10c21e7e43181570eb61e7c3d2c8310f431eec3b8885e8f3f00243b287a31bb2189c3188833045a4d1c9a48583035e374c6d586a311ed1d5e3ab875b2096218c0ab879f0f42189c3d191852c960bfc3ce47a380121d946ea47a1a096168497986bd0f3a0e9c514479fa096467c35e879f0f3b00ec2d4944d00691cbe830875685431af440f41578eb6497443181570542086c3ad46bd80761cba0abc2a10eb6166c3ab88330d1a4a1c9108157009a1e843ce80d72c961b6417e86bc8f431a34419934722a2242443094111eb5055e01d868d2096488441994eb1e96166c0ab839b1a964d849a3803522a24b747ad479f85fe29a2150c75b0b361e743cf865100761d6c7a5879d08f21d5c2cd879f0f42207c20e82a08f431d6c3cf884d24411e7e01d875b1e96052c3ab850707c652bc17f8771083d1e7641e8ce88f2f596c66247858c4249923c0c7bb2bc11dd6ad4905d25051dc63ab844917721da680e8c0e8eb720fc66c4541813a0ca229ac5410a69018e17280628eb325fcad44757908231ea3a9c83f1fdd0df601d814f2a2d0dd601d80a9065649c41ba837d041e191c2bd94e709f2155427b8753295a41840af4753805e0bd483b473781fe0d141c4473595820fdc62d473382064442189c6cb06251cc699594328e5b1644161472b885e0aea05ec59301791ca625d8f0c8e4b12243638ea30e3751cc37546e58d8e16441e640d58f2a26ea02fc6330a1101763c989ba80b71b945954059885211aa01dc05f0076035451e8a53203a113c523843f0e36016425d805d00b61c9475c405f80764e3c41a901d188100ee63f8a951466218c1fd89fd00ba016c1f2833900be00ec1e8885526791c6e02f805d00b61c6a392c3cb1e651c6e5a38eba80b3017402d80591c260f2c6f94717831e3812387c7950fbd1c2e36c87bb18691c1e6fe881924791c1636387450dd51c0e17f84248e030be4921842310360e8485a92108dff2084a2846f38b363f5a35ec81f083a585a35bc68f27e11ace180878a8d4b0f7471f95cf1f651a861558f948d3f1e243c783512c2d1a6e1a7821687bb4ebc1ee8e348d274b847ab468b9f2a3e1c3b98f4e8d0f21845fd467b8372082a33cccab0e9e31ea33acd7912fa3612323c08b01b519163228ced0ea62e92322d3fd27fe1d445c3464389722c5231acfa91f6e12d47df461daa62303a308c6430aaa55122fcce1508a517de1b0836b17d117d641088231a4d17ce331848d267d170e1f185c283c7078c09145d58baa1a4a2f7c45d08ca3ada258c42f096117b640f85a98b52169c01a45e798d60fd45ce45e198e210fc65545df95e60fd458845d590c61a6a2e9cc7107ea2e922e8cba506ce2daa2e7c6d30933126414345cb80a6155c90845bb890e4d7a082c073048604122d8caef07f6314a2d5c841195916966b98d4d0c1234ca110cfcf05b1086e3179276842b1b8417b878a8427084c10d821504423b42109c5a50426087475545a59d523a9a194c2f906511606046938288331064b4c44798dbe1b841f143ab88f257440bb86df26c21e2c20b83aa8aef057c91045759f5a3d543b98f9e8937126c80745738b4217fa2b8ccef0c16353a2a3c50506631a0c3274085810a0cc485e45458206162a2a0cce10c222b0229fc2f9120d14ee1bb8661247514e640e921c8a6f198c2468bd90185)) (q (ReplayFast.packedGroup 6 0x36e01d80da806b00ec01a422380763f5202dc86100b633120fcd5ff07d1016e1118863080e176402d828d19c207e468d901d0c2107e602a8b29086a277445d82b312aa08d480e8c0f0f2e07e478281c7250e336218dc7930fb6217c21e84668447176402d94eb10c6088c32b865d19a1088e671886300b6088c2ec8ced19c20c6c68d90630c23537c1f88c5b0be70e84224924687c309dc1f88611136d0c6e02d94eb19b2164c146831a8447218c2ec805b29d60a3402a8ce319da32e43978ce119b215a42c983e10d36277437f93350be6256467384e9012216e46748125180e088a34dc69b1a350f8639783e1031218c434dc43129aa303a33ec6bd2421176666688630bb2101c531805b051a01542c88b29086a48bc09287970c77418460745d9999a218c2ec865d19c117662c888630bb2016c6718a63051a33b4670831b8ed201542188849245e23b4092860317a209dc1b383f10636184690a8c5a8bb3189c53183e18b0633b465c872f07c233822e6c431181d016e430805a89cb320c3294409906610242224495838e4a1a203c6650cba2c8a04cc6c7105244ba02dcc7b01320a3467184e519da331402a842910c6338432e89af139a21244bf895511da016c334868d14c6333498e86a72b524a0c113855f16520494108858d251202446748bd105ce486a02dc42900aa3314670865d109223b44e890c5139a25544d7891708d6316c24a88350b9a2f442ec8ccd25063ba402d81251052339c308885f087a101a308c367085201543c987bb138233a437495768bb31684116864b19d2138c17389f280b720d421480550cba274486289cd12aa26bc48b9283024a016c203c7b90bb208d4594405b885227344aa8ee90b222124476843d10be1e4c4e0805b0dd2101c4db45d98f72089c833820b2462303a2e6ccc50cba11ac62d8835085201544e889a3218a27344aa85cd199a168411692870c9633a40e384e30d921ddc3c9885f087a104440785d90b69173602a8cc50cba27344aa9283024a1734301d2891bda089c5c445d9824a11342d785cd8f2e419c60745af807602a49448ded167e42ac107446b885201544e890c5072611ac7e881c705ca4a1c3268209199a163c4cb8ce889cb1394662452388ca49b2272cce310c633b463d8429195e02641468055139a255465c872f19c24cd402b84e323a6333224ac60714c6346c127935c87c315a47d0409990c202621afc09f2ac50b260548b3f041e138ca4341f78db256920f9c1cd07c22414b0641ef93a2277482489850649058e33581631e0a41944a881ef1aa1058e0f981f7137104c60e682c88133331466c8c7b06be026414680550b26195c67185230e8619d432280090d9210a44e789dd109223a44d48959121633b42728c5b052e04c45e8836705ce55dc3bc86e904ee1e4c2dc8c0f0a4230ca098c2970cae10a402a884911fa27744b1895910621d0c2c991a91a3204c4290873b10c6125467083fb15822b2c1f58ccd14c6058c33585d8826300ec6f387c50f8e16bc37485b9024a04c43cb92891d8a2b022d7c03b04c2537409287971d8a4a22272c42909c9148e146809906be31ec6718ced0cae10a4674949b00aa212448584e518b654444e791a9181e0fe4a728b8717a2148c2d794dd19d2195c207879519ce0a5c4318ce114c612c47468acb29c202a434d832a8a47015432b89dd12b246a46078593245e4d6409285cd0f2e2b0411f928889cb0e4c21f8fd108d64b7c17281cd17a24b94594440f90ee4c043f0435f99b2195c1468c7b00aa0d7c3a18645001258f41e986d9053e1eec952829705ca10a4424890b1fa2316a1afc6570b260a3404c8ce318f60154272883508522124485835f19ce1b6414f87bb0f16138c17287530cd2217c21e8523081d0d7e02a865718f6139421489dd12b2273c4c888350b261bf49428ced06be4f6c2919323105233344318ce10b9a4c0c1618ac10c0e05dcace86010c06215405b45cd824a419c60782770f2e2f446f68b3f24e2040c4fa4523872246a4607435f80aa195c4ee88bb139e21dc3c989c10fc22f441ad9271065a2ca404891a9039a0d7c60744e58cae015427284291092242c62d8fd105ca592c67344e58cae164c02a86c718b60e4c41584291fd5113e14b83d2880702a4107409990c20262084c7430bc9026665c8cc519da336404c8c7b19c61234331828d00aa10a44e889cf134626444a281090cea13a467987d70a3d0426246934b19d1026665c8cc5013204241468c7b19b2198c0e380550852088e3dd86d913a24124aee91f8821332e4662809918f61d9400481e7038e338c2468ec90446123466b8ce502121cfa111c48d0cc6100a084c99312b2262c82486630b2647e49e7863d0b7213942e68223021222944bd867d1e161a742c18fa48133026429187bb0bca1db414f8819102a55147fe861101b230d442f8297089d1796b1e8ffd053d148e65c8cc50cc6002463d828d19c61234214805508065974672440380aa11646734099997202647fe84032c96336466286590db21eec61a963d0eda0b4c41884e31fce218c671848d0bca3a5c29145e58b26250c49f895520924f3c31d86072cc6298a201ccd9198a33b43b2800919c6123432c805518f6218c2c18fa50ad2116466e40998132100a256c6d90f761e42201c29f0f1a) (ReplayFast.packedGroup 6 0xc9641e8c4e839319541924083810607224ecc0232a950aee42082ba93af20f49114119908204620e0c83f03810b3e167950693ab20f48d940eb885203aa0e2c8210389272e4128bae86ff19841bf49c9a652046a407d4bd101d1fb6a5e87ec862720a418949c7a5ca515c59f49b9954208dc5a249b595322c1a4d9c43508522a6a4d8c29506e60b624d0c0a12c9105a6244848718ba2b0c0b48cf092eb20dc40d89750f2d267e1df83b9073a267c8c480a7133b0cb44ce832a933f4b94938899d86e60c224cbcc1f0e81237646c850b02c223724c3c37305b525f600f918892f712242438ac28a7320c429c4979814a013a48ec6dd123914e642d88d680c3054c29c806092ef1b6c83c45f981a217e24bac4a70e8124ae253892a92e30e7408e85c492cf04741df49658abe49b239dc44b0e75252600b892685230a444a4495b8abe539a4a8c429086a2c624a7c42908622ff215bc2b71819191e10792db0c8d2536340892c92971e5c1dc494985ea099a4a1c6f3084924fe2a887ce9277028ca134939886610a45e24937908220f45ba48ef903223bc3fb43bb82c20eea496c5a113e23032495c81d073e525a494c3b9077e053c3cb4927886210cc5d44925846a0cca3e8c7d10dea206c628492386f64f1ca224921890a068a48fce11274a38a42658e30923b04741dd44398cca10e2489c85b0e7124462538796921f0de403982e282b3045c0ac490d8fb20842482c68d268d23d63a191a08daf1b5436b811c91e7569ca4e48f187c656ba477c13f0b892396551822f046a2b7a471c2351e55126e36a849a8af715fc2bd80da887310e409982c291c319ac21a95e89153210445448df8b32181246ed3f10aaa236246dca210f1923662cd964291af088c40f48d5819e1a5a468c59b103d232e0d783ea918b113406d48c385ea0c9a0bec44701b504461f5839902fa04441dd411d82aa047245fc5bf116f16741f185c68b871b7440c86db0b8507e61d081f9084106b621a81ac909b213403882de88d310d42344581828e1602458d0e305b522be08981e4823b050401a40c190720a5c45680c1023922b61d2959a915711249bd47c78f8e1f1406d45ed90b617b2454c83d1939229e21a8e68914b088c2df48a38c4a05922b9c6810ae52286283878883cf02a410641bf847e082c0f381be913f1ef43df80da9137016c67748978f7a4db42a991de90ff4b7418340878126021a1f0c82125f10c6e3358595208903a6092924c80b721841f0887f11360c6c02d80e924ee0afa43fc89710fe226a44bc89711370f84589831b00b60154671882118f62ca44318ce1046a19844ee896f24ee336408c95d7024a4934666431b99c6208418d860707c2016c02a8b29086a225c310862520a603a4676883508923d5c6708ccd181e08d418b83f919722e1c58482930cc201544ee8985263a499c3348cd91212485c9104897a03a5372235c83110b6207a18dc05b112e188443183e11626181c02a8ce310422ca463d8ced19c2333411a8661062e57a493989af197219a4335891719b2166c235923d2442316c67484e3106a0c6c5814899829a419a44bd4dd23521cd2442c7bb110910263468408912b0dcc448c37901b522169ed84ab2c7921c641887bb10bd1ade06782448c771a4406d4523a4ca17042cf94f087c333b435b852300b621c44318885002e21ec0a3805519c620846708bd119b210cc32a884911da0f8431d488599da016c438814729462212446c66b1229221635b805b0a4621c44319057028e01546718821110a2eac65c8ce1199a0c5c5ee82270cd6380466c48858a4621c443fd05300b51ade676805b0a4621c4431814720ae1adc92d8ce320c2528c944822700aa338466c8ccd181e195433584312b851ade02d852310e2051c35b94a300b6218c82b805519c6208465c8ce119b233342b4866b294e2edc5ee84e9038e10c46749245181d1ade0ed90f10d6e1c04a16487b89fe43c2174c2e91bd921c6291805b298653722c0d2290049148e02d887110f653740a385230e86191400480c70b89148e4388ce300b6537482b81471406218c442858f0b36167ca518a7d19da303c02a852310fe31ec6708ccd19b216045e883910caa19ac04c89c129ca1d4c673879319d2138c8ef4885a9ba220e0a385c48a4701546768cb919c2197c2b48523062d220631c908110bd21fe05494f090f721c407445818b02303a1a4c38706920d2c42f487985be460416d4873864e0cac07a838890e3481402d40c79032031a435c2db265e0b7a0d0c819103a06822c0c27717a102c607a80b0807700ec2c046478076191a2f6c03b0bd916a601d85a88b8700ec2e14479807611e21f1c03b07c5080e01d820290d300ec556411b8076046a05cc03b0171216e01d8c0890b300ec6a540ed807603b2426c03b2bd9047601d811c818b00ec062400580760012408c03b215901d601d8074804b00ec012480f807652fa3fec03b2a651fde01d92268fe700ecb4d47ed8076535a3f5c03b2bb51f7601d957e8fb300ec76247d780763f7a3e8c03b2a311f3601d95348f6300ecab0413d807604f23d3c03b29e51e5e01d950a879300ec1e44791807654023bbc03b295d1da601d92a68e9300ec962473b80764aea34dc03b286d184601d91f08bb300ec90f44078076478a146c03b2275)))) (q (q (ReplayFast.packedGroup 6 0xeec0438b6f054a2bc45b18b7508e60c0c5bc8b59163a2d0c5888afb1d662cba5bccb7b1cee2de25bdcc7d18be09646814b7582d22dd425a8b799db239d25bacef9031e3aea5b7c7970ec2129c5788b6f16c612fc2658f7696c73af40c78efa88fb0ee440b83bf073a206c2de8155024a2b5423e91ff01560b8c16c80cd263511f63178451049214cc043847d1683067c5784ad58fea1fec1714ac5903a16fa043d45b0492021c5e04ab98eca21e226ac97505aa02fa23ec3ed0bd6135423e4a2b819a0a9208ac115143b21a44dc886693fb12bca9d95cc899f133c713419f93fa067c0c78df293fb3aac0c98e02937327843b095b690d32c9c8a480fb06591f6e1cd879701ca2d8a3d5c8211455184e22884c10c262ada34bc7612ade1b64b1587ab2aa918a6a8e87888b0b1b7c23e84c10a061612145c031168105a61fb8b10822b09241df83b9203a045440e881710360e7422886972312012c91281690d3e226c3188d1b051657bc80a806d156e3df471384bb1f090a2e8c4804b13fa287459195512add05a634b9225077e4624025901d08a209243ed95ef0c524f4c0368ab71efa3bf475f89b910d20a2c2c1816915723e22434c69515aa3e323edc697077e4624025901d0772205c40e8115244a114412487db051605ec4348ab70b06226c3188d1b158a3e22434c63100d91f6e0bd8631276d1a5e1dc83bf203a0e7408e88d91036205c40e88670d3e140c27e869710d2114431787da8d2f0ee440e881b102e407434f8ffd077e04540bd869711bd1f6e124853515b517be3ed818f0bdd1f6e7778f030fb63bea5b7cec1031e3c025b4d309286635fa5b3d4190585236628388d896cb20fc4208c9096c7206c54d879696c33614a4d8d7a968f0f6c9908034968b29ac53d860914dd2d06283967e953f324c0d18d36953b2a743328657153d2a6e27e878e8a6f35cc68f8d091ad214dc6b6443ba996193205ecb5715d234ac6ae843b0179021e5af8a9b1a2a10ec04344ef96ba34cc6b28cab15de13bc6b94b3b9aea359c3358d4e964f426c02583be8c0346f43004a09806220dc50446139576184a592cbe30e9e2fa2591c2e30e4e0b6236dc4a70db52c7e8a8860495c307d46b94a1d8c62462400f953b22a217fa286c50d0c091b6e36d8971143917ee7e38d130aca35ca287d00921221802286c1ab0bf5136e84895b302f50c0e2f1830289ab1434018850e89a310ec0498320899f3e242668f7c879713441e584db099e13547154aadaa6e4eb49d88aac8983130457084bb099a3e0a260cf7b1c4213047bb41ed9bca377c25d8e6500022c7c0f68e84964313342608f68963f3a3c25d8e9089af172c8af44d18796135c26884c91c7d135e71784d71f492c6640d849b22a20ef258ac52924ea1a9255fc56b15c5134e04f858a87970f2c26984cb099a3902269ce3b09a63efa55ecced197215a46704ab9957e2ae42b48abc95c3388c25a8e24958f3c3c0c78ecc958b2b1c570856715892c4e80a92c3247d2ace577874f15cd1c5e0368ab28c27381c38b818f1bf237da29ac6130a692b1e2b2856b158d2c2e16b82d114712c1e04784fd12952c0e7e38d131a6624646b94007800e1e2a580c35106012bf63c5878d011e1af257bc6a51135136681383be87973ea47d084d91c590f1657b83cb078a3afa57bceaf1e6d2b7e961847c95af3ea47209537099a3c4c7df4773a3120efa30dc7950fc115d63b985750976186a2a2c54d0a892b0e3658795133512ae25580b482230e6441c811095432f5c5508be2958303642ea491f9c3612d470e46a5923e1a9255dc193157637d238bc7171be92aee26684bb1d951dce71c8e190ee6390a556d3ad2751186e7dd8faf0ee63d62309c6130c36183c569461395c6184c69f44c7898e3cb248ec81b08f91b6e40d86db12392a8e5c684e9172d2a862448bd9269908c601e8b39159e347c6448231085e36a4a274a9b95e235d41188b5e95332b4c69f823116792a561738bd69523199432b8b42951f15946894a8b904252e22c4c1010b112a1e2b7909283e710bc0f94a858cca210421782c294f31224a468ea294ef208c4e7899109121bac4058b2a94e7159c53944dd8ace121426e45378e8a1b1c29b4a73890a125c26e45739076188c0bb85728fef1fdc3c8935094e3054492e48efab4223ba198c1db29060cc42d485d902e529b60a3849294b70e841ed879094af49c497283452cc1294e8e9928709f6076401a4a13a0ae284a528d5a1149f2ec437c813b02961fda526c3bf024a0b0a523c6eb101616e24e4cf05024a0b22077c0ef029204e44e44a3d9e0a049407743bba3960eea519c23d1d59279630c94c113c9289e0e68058855b56a41568376944316544e54a1f819203441c348b7ab4216fc99288b681e30494078486f907a1b24a4c886e9433321421248c386f6230a509c23f028e1894a684a0da73a1bea504c4a713fb18c4a4b4737a4e21cdc97249f78aca30624f6cc8b065504fe5d886f902a204fc3fb42e985d249c24f5c56b0e1d27a6a04927523a5279e2b58d0693cb1d8c49149e186f627823e8d3290fa1278e1a382a4936b027406d45018a0226d24f0c327065a3f3caf846d78df2568436b8bb0807f4cdc4e486f9103600fa4dcca27137125c640e89709293252457a449b8da2126a4edc8252381) (q (ReplayFast.packedGroup 6 0x5944578213021e226ca9c845106f20c648ef84730a062c2c2c384c086330de444f4213861606143b28009121e11f478e8edf1efe041c0d981a9008e39f478082131181043e19691d9021e2c8c26041f1ace60c9a073c0b3077e00dc98a83b9073a205c40e84511f4e039c0f8886706f65114a9c8319169a081c16c81b703524eda18ccfa72652252c4d080c527b508863b280090d41081e3138a630d2a2cec7c6415985020eec69340e78166219c1bd9445246a0cb43b091d9044102ce0738865272200dc059831901ce228c7d385f52a7213140ac8206898b09141ed894b14d6199450742459522347432d8b3882b3228c2fa8ca9035a27344aa898f2a72226c2fa83bf077204941c68159091216e440586eb033f19d433c92df164902ce22880b307720e7491283072a7253043e482ab2a423d42059c0b31af90596122894a816700dc7d380b301ce228c0d6816528ee208459b89cd12aa263ca9c845111360a040cf8e74862b4af433a419f90420efc1dc8f19024a20741c6881710fe05647a485b9062a202c59286ea82cb00dc262816528ee131401b8165104206b47d383bf0772049409c881d033e324c4e689551a6e282c2dc85931acd133e02c8d1d039a2ce2262c0e7006e1894a3b803701ce226c3128607035a3e9c1df83b9024a04e440e819f05022a7a23ec2e313c60b7a18cc3bf0772052440e881710360642103cca118d635e41c98206848b00c428385a92cfd07c65a383db00521faa0c7c78f16021e22073c0e707720e7440d8817071a207401b83bf024a063c0d682452b3217d444d803d2a7216ac18c81591b0e081c7b381f0877712142448d0c863354e444d8149027211443148191033e3ff46be82811eee3df42628a63226a3882140c487091233ea122c0e70772206c40b838d103a00dc1df8149031e4e442d59539007a06b42fa889b048a36240ac89cd131e361c6408d7c848b226c2fa85ab2a7200f40d684510322160c0598d7d160626bc78d8f891cf23dec4de86e92a120c643f381d0833f59fc04785071295039e30383b91036205c1c6881d006e0efc0a48125031e06b407395990bea226c01e95390b56067c0c88d8702b207c4103cca125be2f8a0acc15917ad067e01b818f077e0ee440e881710360e7431380e72b32226c2d59539007a17d40db838d024a06b422888491216067c1038281038e09142f184e48503104464b853b1639091656a84c0840f0ee41ce803708a20efc40e8817103606dc0c7862701ce566444d953913b2067e0a486290d2e448c93a894b0a1a161428388d481cf4e4407341979f8e2af2073c037031e0efc09281490772207440b881b2a7200f4303838d035a11442fa889b01ce06446c48d871afa1d3c55094b902b1039e31383bf036a06dc30383b9073a052409285830982178c07384a71646287c3f540e78b061d940738f930a6d0646583869e831f4c5401b418d87ee31c20c0c3f718d1021e40c9123044501be11a8ae2806f00dc593806f0ee62b1401b8b2700de1dcc80e8086816b0fdc62f4087806e2c9c8a480fb065a0ee40438865077e00dc59380cd103a03f49f79149102e585c064806f0f2e0e741dd80870c3e060407d84d9054e02d491294c12b4e0a94a9c82ab1ea23c0c7618ee11e76063c88240b5819a585c44d8af1019e4ce409293ef019a02d42399643230e54e45b185ef16f22d7205ad3ef2a722dd45b14037a03a00dc06482451b42067c03689fe806f11440438197033e00dc1dc83bf2722207440b839f231225f4026889b02f654e405a818d0c1a5734a4b85592a7626c44488b22831b133c7be8e2709762b9c7c2897b040e3fca05ac06d0d6e06443a4832c806f0efc0cf819708a225f401b83b92902207440b94c1244a45444fe87c9050254e4155860d1f2100de04380b50d8200da0accd2f25be322201bc451033e065c8a8806d156e02d44be80870d3a05648c4801b006e01341dc881d08fa0a9c77e8ebf1c4e06340ef8e7a88fb1834103c6b50bfa14c20acc19f032e454405a8125035a021c1dd83b90d6a207444d95cd0c9a183449040b59136065c4be819f079602d40ac86b709b650bc1038191200217a20acc19f113602d41e58197032a114404386c310ca45443b2806d0e321c7c3918ab702b2133c026860d077217a4340838d2aa21e2c54e847c833f065c04386130d7e0efc9c889b9010e226c8c4804d0c0e114435d8533140254e40cf947715ce2acc4d985ab14ee2b3a500c89b0c5a11442f5892baa721302309c0870d7e0efc9c8889b1256454404386bb0c2614cc29491ff164649d2495c19722a218b43038087113604940d6892102c255d2490c451192654e40cf8a9d159e24845644197877220742df80870d7e065a0d2cb7b165d065e1df861f2bde1144a9c8b408327065c75f81931c4d065e0cb81a51be517a644d845105c60b643b28fe70e4e130455b8bc11576378a043c087019238542fc8b271b420924500819f1486292a08ac8171255021e50e901d010e04545b784510bd20fdc63945e9956e346c01e8aa9156a2ac45758dbf0bd12dbe3188087a03a021c562cac5077116f607e8b2688fb2adc5548ab515ce2bac41092de810f1144433811504920efc1dc9337024a05542de8817073a1e5ca40887f113618bc23e8b27229203f4066853302f6) (ReplayFast.packedGroup 6 0x1d04239829e87af090c1eb45599fce592a272c05909ca3f42104c2e5041114de2b492728a43166c0a996428a2f20cc48241f790621eec8ef901503ed08be11b822f1695140e1fb8aa889cb0b940e38208862b2d6418a853b1add133641f8d6684b7381c12d84cd0e51136e552866115c513662469475018510ce21989c0897f198c986447d8852322223bc6dd052111466978bd719124ecc631440d8cce024c18e429582060a521e2ccff0cc6345a1aacae71a4e356c65095b516a50c5621a8b5885ab170492688151bd10ade58181591f4107f621981fc852b554c1c341cfaa9e073c9f8427b98d60fdc5734221816a2b22103c3150de1064e65082e717c5021e04385c48317103453b417f93ea14c20b2c74f007a092468d8a77046102be3b2847c806f02bc43280368167059463e4037a03a02cc01b87c908a254e49c88220806f0ee401b94d5006e02cc40d91231252007c1ce817b244a1d920bdc47d10f228ac59340b3a03a02ca09ecd670cae34da059c3b9006e53540bd8037016624a48c280d301a21f3c10340b3877e007c016839f027a05fc0bd839d103602bc01b81530166129437b889b0c1a18b443c818b255e0a542ec819304f601b2059d4c102f6399c51c8355016624fcad38b2715ed06fe2148ab4816705ec7338a3906aa00dc0a9802d073e04f405787bd0bb202ca0c9c45115b502ce8d0817f11361834316818b016601b20c5c451156e2acc7c7417b806e535423b839f08a204f401b817f02f61c9c902860d0c5a0f14639417b877e0e7c09e817f1036205c228803702a618b40bd874105aa54e40c98af082f704f401b81530c5a18341cf817f08a21c841e2817b2b4e54e45588b27032505ee3908037005a1d7c09e80af0f7a1efc2ec8451073e05fc0a9862d0c1a0f1400f802d02f61f6c434871682f71144316860d113654e40ac8f7c827b40741dc8837015e00dc40e84d9037e00dc0578837103a13640bd839d031624a409e80c9164e0b7c9578ef5040d062e01b80af106e207426c817b073e02fc253811503160d5415b84db234212fa26dc01f005a1f6c27e86bb29cd12fe00f8115094e207441b86bb15ee1ac44348b1f097d1366acf91c90d0224a4239946f125905ee0578037037e00dc0bd8477952e24a20bdc17b015e1d7c40e8837005a007c253811509aa11dc1df44c187ee31ba23bc89b08ee1abc58f447788a224aa0bdc81d106e02bc01b871f02f62534340946e82f705ec0dfc1450c4606fa0bdc39f103a20dca4b817b0d6218120bdc39f02f504f61ce881d125200640448da10e3a04f2057d01d015d0c460ed85a70a0e1942103cde7011e02342288a8d2a721a2a057c037015e0c420fec429178d059662f8bd327663442057c16510ce081c01b80af08ee0ee4a2281fd124511de01b8867040e05940578476897f0124ac8447780660c1c22892050df6226ca9c8d7d08ee02fc69b84891b061d1c7bf447794c6189c7be84bf1e9902be36f80af0f120ee449184731ccd0a0632e8d7482cb219c1408037006611dc10380af060e54e43b1889b0ec21d0c22892051afa136469b84890fea14a47b7847300463ddc26081650e1a0b5479944d99f023d4425fc48909790a06019803710ce11dc10380af060e54e43b1889b08a248146be82812a423d220b2c939098635fa057c01f006200cc9ed816515fa141c05744778ec212fa057c301019a02bc23b44c98d8e1c4494086ec897b34bc54a8c888973207448e44b58e8a103a23bd07729e2556c10642d7885232aa103c03705ae12f410384b5097223cc2944207806e081c188c92904875a549744207806e0b5c25e803308ee481412184c900663cc4a22953900663cc423a801f0ab611441fe889b02b23de47a48207094e54143e99167015e0d2c7bd8e751ec6145c1888bd2899358ac31484bfa9aa2782121c03705ae481423a84bd08a212fc3e49539094e081e1218206897f489401b94d5097e0b5c01992af003e21e225fc2d70e3e1d9225ec08f08e624a225cc7ef0a5112de4e781a3165626442d644b5ab422cfc1ebc92906331b7c072c0e515350b5e01b94d5006e4814a9c886708a218c468d83fd11363df47c284b509721fa43f78f8a8487192c2ae8698842701240dc821082cb1b7c31440b38b7a02ca087c34b070d039e0398243038502ce073943f01663e9425e8f9a81cf039c31a4037a03a00da073c6431f4212fc7cc40b3899212dc7d940439a3e34cc2b48cfa806f4e4422880e710ca043ca9c803705561f243b280091f2900de01b80b3262a039c1dc804310ca3e9c994894b07b6043c6be84c52a720efc092839d08a2226c0b2821309aa361c13d832703fa1d0c69b8489283253e213dc2d707ae1482109c9b106120cac10983c90a51094e3a78d4c842740bc29384c082cb3cc4193837300ea307c294410f806e3e9c05980e70772010c994894b10ca0e7440d83bf160e4f6c0878765050e11f42ae8579036e06cc361410f806e02cc0218fa72652252c9ed89a1113d010e0738865016600dc98a8451113654e40b2815900861d9400482ab0f923eb2021c3b9073a0efc7d38185075a1bf40878f1906160a9c1b99671061239d47a4804304a609ec46388c9213221f485f80391e660f5c7104165806e02cc1df889b2a72039c34e83b9073a11447d393291296))) (q (q (ReplayFast.packedGroup 6 0x10a46468c91192e305c62c44c189822baa2acc55907a51836306846504b5185e2b581c08c1b387c590891e897b0be450c42f78b4228a216bcd2f0cca2d62118cb5d0cc235ca0a7c02327a627745b3896318c62b3c68b8d1f182e34720a2c79513ad017680e805d0ded003e4e68b61131e2da4007405da3520174a6a814500ba21841df814f0461051602e814510c612f4a6a863116321be20a2c6f7097a017416b82f7028a53544cf4145a3520512007cca11aee2f8c6bc8367001d051617b805d10c212f41df8145296604940fe8863031a4f4c281872f0cba13ae63483f715c50f5e63383f715b10bde02e82d710c60f5c12194d5134202a493882f725c913965b2802316cd12f6902805c84b355cc677405d8dee218402e422f8ef614c2077c5f50d2e00f46448c63097a0602057c25915cd017616b805d23520ee41df838d024a4ca44318719015e03bc7d3894b0c8e17d41ed84b116ca00f44e788491322242c12b84e509d61c1411784ce89cb2d946528c5919123244363882b21b112c66508b531ab635a43069213144902be38c83b9073a0efc8d49391015d11463238b65007a273442484b113b906465b28ef10302073458840bd98b20fdc55a405da352017405e82d7077e052427280bd077e052416b805d065e218c01e8833035a2d949c885f5139e21244c8890b04ae0ee440e881b03221b0c22884eb045e1c122f0d50917ae29dc5f144cf899e318a272c3db25de252a262cb65139e21244c8890b0bc10ef65378a6b168a1cb202ed1a900b908be244805a80bb0efc02e80bd02920b5c98a84c480bb02f41df81390292049416b9315045e0ef443184e510821a5c5248ca519422f1c655852109fe1af43a289570f1221dc02e44e58bea06b44e789cd109221dc4aa891b12161ba430b85210c5a13946a692831ae5139634c8d6d0e8a139234cc23525062f6c632843f0f7113966b68be118d203542728d6e8c5b318c2728450896325544b7890b0a4212c430bcb39167a4a0c5a544b18c2e18b425881cd00b231a2316cd3b2506354a30bcd171a3a575c68f4521991232349418c96838b2d946c08d4d195634cc6bd8c7104ae16440e2422f8a4209141de85f516ca06b4424890b04ae13ac1228b6500b60024117860d0dfe12246448c63144e34722f0c25709d618b430b425796ba32ac2f08c7104ae3592316d4330c1a1aba30bc4eb0c2e4a145a9461789d64a14306cca118d6289c6ad4521a62a02f21dec0bd05ae0efc0a4813910c63b7408d4355a83216e20b2c35500b618c40b240bda35202f208cc65b023105eea8f89cc817b05ec1de80bd035a218c290435595ce185c1aa452180b600243b286311a363754222835502ca13ba0bdc3bd106602f42cc8765077e055443c907302f50ef605e81ad10c6063413d8699077a18ac9e98716877b218c05e818d0d320efc1de85212bf6092402d87650c5e14d439486b71f6d0ef643183bf2bde02f413d8503049206b45b294912b7226f40c6869900b61d943178535158e2afc7e942318d7e0ee205ec2d70dae08c439a92250d2e218c3188d1b088a07cc27780bd0e4d08c6431818d0e6a140c16b86d7007a0924316860d035a489434b926b077a0494118872f8d2e208c4e889a30e5a351c646816d1a9102f612294b3017a208c3a5879508651ca63b2862f0a6a3c3a393cb59194e358469795b515d507ce68d81f28e2f016c3b28dd502c907ce5df8bc715f62f5c5548bdf087e07ca16bc6f705ae0efc0a783b910c2535438b47238d4a016a15bc05b0b06346c31882b68e43159c4f342d7a03a0b5a38fc3671fc91c7668b8d2b092e33120acc1590e5d0b5e16b86f7a35200da16bc8610e324e44431805b00121d942c186f702b20b5c7e38fa48e330efc1dc931502aa1c5e9c886be8def160c59680090eca05646e38fa51f8e010c5ae8ae11a251bb66528c8d18fa32846558c97059a322202bcd471a56343c02b8d6c8dd3350469392831ad113ae6528b571aba13ac636413196ca32845a98c6b1ab61ba409889d08dd3328421f8c6a870b13a41c246c39af23284635969317c5064e0c98d788d83351c69586091ad91ac602d8a630c4e160c15b422f96ae2cf459c872516a506063238e8713a102d632389d1218a02d43588ab0816b191c11780b5062e060235fc399073a1d940bd46b79532125c47246b58e8e35b2000ce652c4600020e2c39312160712358cfd11569140e2818bbe8d5f2d5c3a28b528d4310fc5e3425996a631ac6ad825919411a6613d874518da0fdc57446179a4e185c6b440b3904221244e7890b132202cc769851b0d9235fa34bc841107a329a345cbe709862f8a0ffc2e701d501be0ff822f00dd1a06409884b0f11191e21a8429163906360c68aee8bab0c0481b80d90f86175442f461f96ba32ac30f8aee8c87283c4ff8a491482096453a4635978e2aa45df8afb04b22f7a30fcc7104b235921becab5087e2ac217bc37305ee187c1be84fd167d187e3238210815f1dcc02580ae8c2746a4302c863006d17f6b3a804d01ad17be344862315f117a60a090668bb316b43ce87af0d3116f6062878a81cb1af407280348b5b2bf404686bd114200d208ec8d9023916a641a844d21b50f5e43183d68b0f4bcc52945858aba0a1a2bcc4fb0029156e01b88310f761b6477a85591252) (ReplayFast.packedGroup 6 0x1b1c99180c3031504a64208d6914fe2d4c6bb8d41150235ec686842f0b2215a4595831717ba1cb47f5926d0902123c11482330ce204a4367835d212505a6420803d0bea34ac59c80431a4e34cc0b1c6c7085e49b415e87aa822b017443180bd007a00dc07594010ece17d46528b7718b232346508c890dda1b1c141859109fe0a8c0a481150c8e58149468eb11b660f3c79c414989fe4924327881910a237f2037c06f169504760a48c6482232d942fa8b31163a32446468ca1192e3224335860902c61394ae181eb002503ae01b84f2817f165499140bd87720e7402e8f4b023901761dc838d244a218c01b8b65001e012c0aa85e7104201746328c6718da2c442ca95d70d8e410a02ec3f5001e2dc402e8b96816700dca64405d90422e845ca8af30d8e0c6a025c1111735003e0078c65105231b2007c82b105a351a006c3b9006e207440b900703220034059886310c21a5c1ce8307035a207401b940101d6208402583db2b3e25c405e803d02d2003a025c0eb104250043b38697035a524402e80bf098a012c4ee827112de2ddc5ca95d715e502ce00681ad03220ee41ce881b102e00dc4308319031e500404784ff12e217543c585f50f26218c5988b65038a10cc05f400d90c2218c006945b0d2e06440d68037280203ac059805a801b218c0c880370772207440b9007073e21841c18767001a59fc04781951e22053a0cac39d023b047492e400d877221840c8803728021d9c1c1839d102e175405f83bf2c7600320c8c3b9103600dc37a88610ed5062e2c88cfe82cb1d340b2416987ea0b146388c6d177e31bc0b2c3650f2a1f844de89bf134a26640b6827d18b105565bb83f518b1053e5c98ba5171a2e6c5d08b9d059a2e520a4c60918d105065cd8b950c122e4a09ccb9d172a2ddc5c68b930b2221049864115a3a2583c328411187ea31a205ec93716d600f405e40ef846a2382060c3f518dd02feab48b6a817b2e8c5c98b7116ee0b9c4118180816b20fc4208bc2815f160c0cb836b1eea1d54741406f8c122cf2036cc6307ea2e4a02ecb9718ce35746488bdf1ac20a0c1738f2e80972d9469f8d530b2a31a46b68c971ad220ac1c99322806f40748d4805d009620dc01b806d00de1684979868d077e052409c850d12222162037c06d29aa2d94036803700ba191c1df8125029a09143028861298212c42fa80af139a21244c7890b04ae01bc26740af80da0ee440e805d2982012c01b8861029a052441b87bb230a25d414f894b160e129c05f84d50b060b4c44d850f0c1901be44d8c810e9e062a036c037009601b4431806f088a18c401b868d25e6017441b86db039e237a037c0370d1a4bcc02e88371252129c496406d80ba012c1dc881d00da181403792e9141224a2037c60500da017401b886129822d94323816509dd01b602e803700da0ee440d8861073a53041df812516ca012c4318153113621a432394910c86187c05789b112ce1b6c41089dd128e55f427185bb034a268427a80da80db00dc025805d0c0a01b405a92e9125201bc4bb40b58c0a01b401181fd077e04945b281f3032a22bc12480b5060e08842fa80ef109227444ee890b2092256405e84c105ce0f5c0c880591d9e164c31e91391e0902d6302806d00ba00dc43084ef03fa2d94a7f816480db017402580370c0a21840fe83bf024a2d940aa815300da524432186350c3e206c3cb82210db6226c05788212afa02f44e889dd09c6268c4a385bb034a0c6426086c90ef901be318811480db049401b804b00ba16640a0815502a630ec321853880c31d3c53b404b80ba012c01b839910720a5c1f385f908a603641ab811103420302025d1a900ba20c40308613016a012c1218929006600c400f85a710c201bca60806d14ae1ac2037c04b29aa0174025861310c2156c34b81fd016a52cc110827b09d619740b4404b816a017403086130c8e00f403783b9077e53041ce839f024a21840258fa700da1a5c1de803507b61ac2036c7bb0b59012ea6085f5007a18ac12491892bde0134025806d065a2a9455a8ae306fa0d6c492406f90c2053c05a8613007a191c02e806100de1a5c1df812502920ef41dc879707b6530435841698bea27344aa8a6311361224819825314ed053e30980b52966208c281824927a618ac01e864700de1a5c26089cd12aa0efc09281950a421cb418382e715323bb205ac061016a053492e40eb96a635ec5f181931ad23284635823506ce03aa05ac0610c26086a030d1a900c2535405a861300ba0efca6081250bea114205ad31500c101be0fb805c80c3017403085b3006d01868d480610c26017443080b525d224a40a7806f03fa53044cf81bf04f5053e02e94ff0f764f6c15b40b58c8e01be30980612966208c5b283bf024a053a030c05d00c20e6414b85e90539018630980610c2602d4110862d077e04941dc839d0c26191c5b2949104f6208442488bd133a02440378169154918b65b294910982191c13d882113a24124424890b0a0602f4173949107ae4ecc0c8818d98d2439463240b58c2652445b2805d29fe1eec77a827b10c220840c681f7042a59344b382e527b614d405a45b3852e0442267c4cf191104c64a88130834b06945644221a98201720dfd4b304421234ab293d3283218b42d99041037d18b65b29419261a530413d41bf837e)) (q (ReplayFast.packedGroup 6 0x13fc2c693432b42157c07b87df0f261c1c3c6868f00b90a0e17c80d7014e028410d80890eee1fb439d804309f21e3213ec6c7139509ee17f87ec816b20844d792e309da09dc05a42798f26477a0abc4ff00a61e8c40c815684d30a3c565404d809a27b2131c4630d59095e41a87bb052e020a129c6d90ff9090e13b8d3084671e4c04141d38b2a074a114c6e104f108862cd828a83a31b740e841558dba055210dc6df1535084e2ce85be83ff15541d541fd904242220fac66303e907e621a853a83e74b9c4864099904202620f8c83f0a29074e21782ba83a30e9c14841cf908211620e2c74f0e49055e0e9834302ad06fe06c85ce835b22aca8941a1acea17f400d801f24ba068440d81e12485068602985cb0a11001e17c9211113e001a0b1d26f280d043e06795a7034103ee3ae875f02c60a5ca5282df01f6043a0d2d2570c760656226829329c106460518d2082470e840eb813702ea3f64091418d906a0e84224968707d20b041d0859b11a22bb436a81808317112440782be819b20d422481f8809b01340664181a4ee49741f1862e82e30a3c13c4169906a11243498f5a82cb16444ed41158b36045446841638ebe58920aac3a3058d053e41c9081206a0c1c182863910fe098c06c946d07de17c40d04141969a1bd491b9549002104e60db8212826305dc311849a825320ec67a92508243197c936411d85fe1f3208ad699087500e64458038822313fc6fe8287020f154429440cd83e2041c066830881d7450c10840c38bee174205ec0bd103d03061828ac1110100368d4800c817b099c11140b38956016a057c05b155a46c41e5805a81071b64b37408189fe1a02037c4f901b501b6335801280bb0bf406d400da03a003202bc7372511012eb25961310e1010e3e187c101b500fe5c687511a25003600694d501650036430800d006e174a006c06f0a26017401b800d007e015c34b864710c6055403685f5007a04544d78849122e26f445e890b015e0dac2ef83f5009628ec6358c63046a1d4402184670986526c93687e10882110c248848304d2158c2b7808101060f62057cb710252125402c406f80ba00dc006803f00ae1a5c323886328b6055403785f5139a04544c780af07ea317c6358c630ea2274a057d45b0c8e21244858af3171a2e6c0948569088a181c939406f806e003401f805d10c6015c419806f0d1a111418183ed11bd01be01b806f1042179a037c6470d2e00dc0aa806f06d6516c4d78131137a1d440cb87e680df516c01b8b9d1042274486294c9025205343c240578db21eec02b94b080bb4e6c01f40578f765814b26403f806e174c006803f10c601bc01b93912802191c02b869700ba179c4108115139e103c3ca83f518d901be204949080bb2e845798b9b17462e7433087951042103c4e74057801a015c4318647006e08b4075949100962d942f388211092055445e890b02520fd42ef8c67265a289202bc03700ba015c1b5864728020fd462c8b1118be31ac4208667104249b42b4886318d10176323803f001a00dc5d08b7116ee2bcc5c6843f0726199c02e80eb10c62e8c5cd86cb0f2a048411a82e506560c9c07a835b13be0e24199834b1b590176579866716ee21043238b9d104227448628409018500fe01b805d10c600fc5f48c7119562e942138d8506c207fa01fc03700ba218c01f956901820fd40b28c6c80bb00dc02e85d280db00dc19794c880bb00dc431803f001a0174116956906ca2d9402594912992177c1fa832f00da08d46368c5918ce208c3a685930e560ccc219866905d9017601b8863007e0e0c0758767015d00fe1c18b9b16e22ddc57985d1087e198411a83331b4605c46da400d90c2191c431806f007a00fc00680372722017405e8697007a0fd46318c65023a1644526405d8bea00f436c87bb0f1637f4172960500ba0f4c3a1815510820604638884106d606049368c690ad2317a037c863007e49dc92e814d0c5d00fe3238863007e04444fc8b65292200dc9c885f513a201bc82485df1ed60fd40e6818c82232c746468c9719120444648866b0c1228f44a9875882532dc40618af2822b03045d140f181e22d0c32c8b2e81e3199c32d8d028187289c5cb40bd8bea1a5c5d18b7116ee2e545c98b9d0d920e4c5f8406f97362e545798b970cd60aea02ec1410271010e364875104e21eaa01fc037262a5322013c1cd0b2a009a006c86100861a5c323800d006e218c01e803f272217d4a0089af137a0fd46368c6f18e20dac30d4057806e1dac37d403f801e1a5c5d18ba116e22ddc5ca8b930d960e4c2c888231fd500364308043001a017401f8037280201bc2f383f518da31646348b1118de31c43ca866100ad01be01b8b7107ee550c0a68aa680bb228c059405786d6131a021c86100ba218c05e803701d617d4a00800f022a030c0788043023a318a021c863006e0504420803d072604a41c98841007a010c02b842f00dd010e2d28841007a34ac59c804302c503c67498d2681870454420800f00ba218c05e803d01d617d40618c6b18c631946368b110b221b1c2178a8501e23faa061c84110c600f42fa80370726030c094c2a30292191c17281c72419030e1c98841007a50042fa814f02d204a40618057085e2d2c59e8b57059a2cba061cd811a9a07443724057939e27344c8895500ae) (ReplayFast.packedGroup 6 0x20842668305035a03ae41089cf132206c494280eb17a6121c5e8430599ce10246b642e195f62f845e988e317a1090e5af8c5517d6090c68a421590720a5c456876105be0b6c03887f1122507ce2ce80d88363208424a965d17c903ae13b86e718363b4c60740018002130c5ac40498b3610ea012c049004a1b8c82b80eb028e0e942d74199828e02a4ab8905701d6219c1bd893b266251743e687a7060a0b840f983090af64cea07cc835052e1f1c3a040258092051c82b86e3004a20d4430805b0b0601e43b281990742112407c83e90b8e06c435241998dc60124012886100f21d94247858300b6051c2e38835028e415c441881d0b3e03e483b867b0d4901e682b8297079601e416c40258092051c82b848f0d2a2cec433837b12760c9c01283a528ba0b8c11190550372082c0cc837b08363bca0ccc4531de500961bd83271276051c10a819905ea00920ccc1470b8e2d3416c922d07b1012602481990dc60f5c4308008881335746878d470aca0702114c29710c20b6c16f822900e646fa0ccc147033255c4255879111062064111849b09510fb635a8ce087af415c20483ec833306645f541ad8e8e33ba0ccc0490332220c40e88190b1e1d0c0a39057006e2084a5d8a61167613340d6801702e2088c03882e307ae0d6c3f887890f16138c1728753050e30e20d6c0372976220c3a184a9044601c416f82970e8601c4171835b099a298441089cf11d2051c01b804f0122360c190874704ee303a0ccd0570b3606b401b819918aa0e446564199a0ae166c0d685ab006e3154240819884530f6416f4049845201240a39571095610bc0ae844904f510be24781472ae212ac3c8883520ae220c2e38025051e4dfc19c88cb018206c41088861085d104664b8c3f07221042114c2290091036640e8819102a0a5c48080d908a508a60a3957109561e4425c815d0f9a0a3c11444b98956220c258c4a9044512ae0a3807112f112a6147937f245a533224dc17102b90f660d883e485ab48f427f830680930b5443086e300921d941ec449590420804b2e8c4a88cf1a5c23342d597d6051ca518037092a123c53084cd18aa208401b94bb139e26441008277250a0b5424ccce7090e343a24ad057006e123c34a94bb1676298426695b912fe12546298c3f1fc6306a24ad0570dc609dc79483ed0ec9123e0a3925c890335d432f8d1481d303a417644678402313a22cc1eb21c90bb641082ec88a320e414b87611225111641d8241250e0a5cb2288ad03bd110e0bb862301be039c11f886510c6059c3b280db05265384abd88b084d30e8c134442f85b20e7607a8771237e0042083c0830b1a4d0c08384d2869f49dc92e81b705be0b643fc91ff0a65053e3b282db05be043c03985c1237e5332087c2db05be0f5403991bf07c901de31288bf051e084c41c839d0b860e6406c83c9069a0a3c1d1877f10720074133834f029e591408791bf01560b6403b91ea881f0a5c41c95710b8a171c40c8fe1299a06c406c82d9070e03d4b3e43998b360e6492e8d59069a0f8a204c1472ae21d8406395930dba16021fbc25710cd0d3e0aa834f02e2095c22943ef8ec2571a16ac1470ec20a5c16f813905a90fb614b8839028e220c2e38819103a16747f094cd119606c406c82110eb60b62024c839052e01241f682d88093051c02480710272084482a80771fc10fb60a388830b8e2074a6688cb15ca46fa1ecc14707ae04e42e343d785be0b8c149838720022b9214cc21310720a621e7c95907bd0a662e19495053222fa1d5c89711090b86149837305c104162be80a106f204121afc0a90756033c1af813703e50eae6f68811167d0e96149898683c700d411181e286fb0e8c28c4375858e296c2d480da867f01c41be41e3874a05d409d81e281bf0a5c41d862302ee5384abd8fe10bfe1a2406f80ec8577219c0d2c29702ee53847f0844d1342069425480da84cb0994ad1886684cb218441a95a101521d9414b964504ae4b9493889a1133a1f1c13287410a8a14ca075c0a9028e0aec1ba80ea8577051c054820f077e20d44308765052e0eacb22958314ad01e614b83bf10720eac0a388ad2c8a1f1c2e38079003a028c4f64079828e20e442d8c35067e01e415d88cb259208421e5c297028e171c0d8833911050efe0a38a32842b1fa410a80248757461444f8082873f020c3df87bd0792036c44a80a102090d5e308832c81b303641ab8d9a83870a5c3bf81c300e21e421cec297120253341d188f08733166c1ed834d07c617121bec0a70296013a1b5d3db09fa2b7a1b0c223006a0a849ed84fd258612e205bc453016d0d766f6855f069711843f34343ab3e59dc06d432f88923d5a017c02f07460a3ca9f431983ae1092188c3110631076627f86830a5e027c06d849910321af40ec924886371af415b915f04f50c1e2c2878885e713f401a429d801a219a0cec0a925ca49c4179819d0a6505260a4829c860b06dc0dc9288853b492c40c829c8607166c43d84ff2452492491e81d90d7a37f442b869e8293076c0a442ed939a20343d542c78b360b02162c0d909f2041c46d42c18d1e56b2083c4f9020d0af63b28b14857750ac9bf8222856f4f6c3c582ff00690a8e0a19522853b13fc6fe963703b61d5a148c841085626ba13dc27b0fb90a2e43b805c850f208413b8fe480bb))))) (q (q (q (ReplayFast.packedGroup 6 0x2084371810f00b60304692945b04420c140338b650561043e08783a12416135c33e410f806e284407cc221010d01ae0a583e30f221462027c00100920a5c21d804f06f61d846598298809f0094000813b009e01240a5885b006e349421d829700d6219c0878213036e0b641bc8895094a03e2072cb6514ca0c52027c0490002052c09d885b022a10ec14b804f06f621843b081f3196616fa027c02528b60124000814b0276216c08a80371a4a10ec14b88210dc601ac34b89cf10ee039402d815f00ce121c02781b700e606cc1ea80f903860f9425288c482bf04ec0ef88390b3649dcb3f93f1035640541f2885d0e81045641c83a108ee235a072d45b104200dc6928b37139e26442c18839022a361c34a8b3b00ce1b246778ed3090e3e8c7f6406b88760fda000c00110c201aa033ccff1a122cbc63e8d030cd6074a000c025006e01ac69280490dc60004ab88067067e1e44072810f0eca062c0aa81e3051e51742e28d711032582a0aac33f121e0dd2087c33f0f2220d401b8821052e591448088ad0d2e10f401a839910b60554a4882e513a2431408786c913aa3c243c984e3082a30d2087cc4f22d6329a072c33f00df030441a87910a3200d40f1822302ea48f442a83e8800301ac01280371a4a1b8c02d88210b06516c037800100ce00243b280c50986121c92e83d6818b34446b78b591a9236142b2860f1ba61272000c06f00d60094a2d80371a4a1b8c02d883510420a5cb2288ad0d2e077c4e7925d10ee019c1eb8487009e01c403991d90f8e092c4898743000101be035802528b600dc69286e300b60124410806f00ce030492e830516ca0ac41eb40c187421124905406f906a00dc14b82570f76477ca708785246618840ff406b8092219c037957100d649742e28d710b3e029c01a84a9017b230c01a406b80de01ac024406f80ce0094410806f166e497459d80b59aea2d7c6a78cef0c1e11a2057cd11056233a2037c04910ce5a0c0338025006e34941bd925d00de02bc043c821010e0c12057c3a105f21094194945f01e647640dd4087a8b6133441089d12092043c1588cee80df00dc00d807103420b8c0f287431676133434a945b1a4a208418289d10d8e41243d58c55021e0ed41588e89165233640e68c7a80d7171440e833f0a32021a027c2df05b21d0c1ad84c31a2235bc2518d848093012443086e30092016c0358025006e2bd4410804f024a01bca4880b5280600243b280af213e090c06281b0815f500c09d814b106a0d8401983a3051e0fac0d581a9015d02d6371806f292204ec0a58835006e2bd441082972c8a10ec42d81f716ca03044e78877016a207405e40b5852e016c41a85bf045206ac0db81b50e860f9416c844d06b647fc1c381030a5a40543a0825b0f261f84213406f8296016c41a8445058e296c1ba8399295216a4039876510d60b8c39986a4809f0124371805b00d6009401b8af51042019c92e9491009e427c4e7899100de00240d880b5018b1b9c0628c3f186230e430b8c52816b526ca7b8d7e80df01ac033840e809f497415f957100ce095c25786e30eca002492e9491106a00dc57a80b5137a171440c881d0b3e16a40f0804f03c6005414784f910d5013e3b2800900b6007403885d5031e0af41ee878b09f2518c293879303da1f7c5ae404980d6009401b940310ce012434a804f024a01bc072815f02960052072d491099a2bd441089cd11f24afc62a8261195901be027814b00d606b4a01847900de03941f1822306d503961d0817080df013c09d814b00d6219c01280e5095204ec0a580e5051e16fc0d583e52a52304429987f50ff632ca027c06b004a500c0248037009e35d457a8821292213344ee8985139e23a4ab88b3b257e2fac2e38d710c0e024435484650641013e433806b009e0e8403785c5103205c411140c5904209dc5f08bd117b62f7c5f283af03e101be2e2881900de15fc04d853280df16f406282fd00de1e22027c86700d6013c25885c4809f01c42e2801d103218a427c804f0136091c7f3878b0fe21fa417142478672091c8cc404980d6219c0129403006e497412c833b0aee012496a84fb182214c219dc13b02962d1c147834e82c30f9c0b0905b27e109662cd84790075012601b85770092557c19d8528807748f46fe805125aa00ea10ac2591b0506b610a886680d7009403581ac821f33fc6848c7d165e575c681406b806e2bd4371945b00b60f2c035843b10c20a5cb22945b006e2bd41ec842f0e86043a21dc26907a2129c1f1442f8dc6016c01b882107ae121c12b840989861b8c233868a87b3058493b93f1035621541f2406b806e01ac57a945b0dc6016c1e5c86105c31b8c2c180090eca03ac2fd8dd280d72184b22925d16ca1b8c02d945b006e2bd441089cf139a274447488f9218a0b843a18b250e9e19e42278b5d18a601ac33a42e1a4ba1b8c02d803715ea2084170806707ad0b8601b8af52c8a49745b2882128b61b8c4ee8985139e264402d848729460b849ab83ca87af33fc6898d091a06065c0e043cb987e306c4718b0c848720844e78991250a0bb462541ad804a00dc43383cb2c76085412183d7280606b21ebc59b024a516c57a882113ba22ec4c280eb07da49dc3038d830e8e0ab459440eb836203ac24c43cb90ce009401b821524ba019c0d6d45b15ea) (q (ReplayFast.packedGroup 6 0x572c1c682bb022a10f441c80371042584c083848900aa303c6708c7b17a219741b383b725be08d46748b290436094c038814312f1041e4108c2d1a3e33145eb8c890ad61d3c1b38277108249b4a87802300a234ba01dc033004a0004371811500760116244889a8077298c14b8839006e20843718c2d1a3e33140838bd7008a2ce401d849d10823222022c839052e22b41328044820f20846628d1f1a2e15ac0e08d1d0e9e3f4c13b89bd131a4b8c984803d020e34ba08acc451a6504364ac85b6821722b40224109a02a14c2022c2db05be01c442d89130e7a0aa415a4033800200dc0198087015a011407640f9815a211c218806b1dd230c2076c431187d011601b8431008a303a075c82126221b0403ec4b7100e202498c86ee8077591469b4033804a000401b86e301d600ec3b2800900fa00cc6b680d901da073c64b85f31ae903b601182411ae903663138a631f5100ce32e80d900661bfc64a407d985a347c6628d2b0ad61c1403e8d351316263469b879517ae43144de8d2f0fce030422d8c892baa073c8b581c70412008a01dc0eb004a000401b86e3052e00ec0848c3f1fda338407c957b192e21040858a770402181c2f081a501d9042e14b81772b9655eca708269006e30fc01182bb192e2f8481b827700a2543c6b740f999c203e45458d6f04ae35d207cca631a7e189c6708037187e1bf428986e30cca00f408580f917c1042e0c48d530b2209dc1b393571a6a4fe44c989950ac215b44ac88ed0b6e0c844db8125026a024404b833d24b2221c64b89352aee1ea2084c001006e2084371865d01b2273c4e6899112aa0424595947b1016303c3a786ea8213181c531861500b603b206cc807101201541ef874f0e3500ee01b8c2d1a3e33142b5874f1a6a2f5c15d8cc51a3e20843718d170382347408484c31a5e1b640ab82570076169c06c410994c6189c01e80f984ca3ea2075c001006e1b8c6298d731a6633b407580091b0203c630a865d01ca1cfc40483cf132503ae6b98ced000234cc30a865d006e314c06280e59042068c1da84b6818b21046c49645195502f63d583b5058502d62188461187e128c60d40af8862312a056c4311859021e2188c5280ef210441e8d89195603046c2406785f60c4a027c56b11cd0116423856b268a18544bf8262804b160c3718001006e0564ab2810f008a0a5c02780252af6253c23e8a7d00ce10c4a6f40678e9e497c4de834a804b1b8c000858302b2043c0228297009e538421e81771d8e172479e86fd1b8655940c28037054e20841e089cd13a22554862802500b6591478f82510512234c81188ff02de042c1ff810d2baa10441ef8c88809f189c5318fa0804b1b8c00081590b06043c6e19565104227344aa89cf1322011401b804f004a181c80c84b72caa019a022c76500123e92012c6e3000205642c1810f1b86559441089d1218a00941858185054e0f0437e8297009e3cf4303862704a217240bb94e12af60a24763843d119e234c464902311fe011408583ff03465754644406b987e28bc61640339042273c4e6899112aa019c382803280cf314ca3d8d32806734aca3d8c4a804b1b8c00080371042160c012803300b60564ab294bb021e0b846e18fa1139e5424a6f8a63132209dc100824f0212081a019c6e3009e05643718009006e33f45de803705c200ca027c58301da012e0ac8a63021e3e82012c001004a0a5c371803702b25594a5d82e1001200ce4108055195e59745e78201181500962c186e3000200dc410802500b60134493803302b2189cab2810f05c253845658fa5089e10f41c6819e806700dc012804d124e20d400086e30e8600cc0bb833902b255943b284090096178c385404d906a0cba012c6e3000200940198583030a0a9c1e0817704d25384565957b206e10640ac810f1d8e3cf477190fd1ea500ce0008626804b04e416c80010c4e5384abd90e280030004432800110c60004012804d0c4a1b8c53687650926052c4528033180201aa026c6250b86037c249814b022a07cc2df4025800200943718a6d009a189445f828f006e053a026c625117e09a403b40258002218c000802514da00dca5d86e30c4a002493b80f1099a03aa024c62524ed009631280df052e124c5369277009200dc01283d51fc216fa024c163237e53342df4025852e0b62000c08710c201240438001009e013403394030276052c01280ad16762cdc41080b4815b0dec01b8a5b015a02f42bb955f1edd02b601b8b47051e058416c881307aa099c1f282ef08a5021e0248001009e01340338125004a1b8c433883500b61d940aa890f074a01ac0198213036e0b8c15f86e30eca002441080e506120af42a282a9102215d2035c14b006e0f8c3c8828f05be0f541f54067a80611e4035859d06d5013602780010092009403380c510c2500c01b8d2528b6208459b837b029601340438577184a0c1417286c7015e53d47844087a5aa02b4196404d806e3494043804d11b9031601b8d2500d6218409d814b280600cc07c83a10bb212f2033d4030dc600940248001009e019c2c180371042057c02d8d2528b600243b2810f018a374c26189cf090e21dc687870f1a25057e01280490002013c03386e30f92160c004876505563f0c087c1971ae62a3c676404d80660132033c13b029611e40359403006e) (ReplayFast.packedGroup 6 0x152410f82e52c960214073882f10dd03e600080e5806e481a063c599000200dc433834d018e30fc582865f0caa2f2461c92290b0d031e2cc80c707f62b8c26d865f0caa2b242c38ad8818f0fec91484da804b000401b80c5004a031c0b18697006e0004a6e886101c9039ea3e8c4e81cb01c441089cd131e255462a83fb15c6089456740c7800200943178761018e16fa06ccaa907f62eea012c03700020094062d645240d02fe6178ace804b00dc00094dd0b621d3c29a802500e211c403e884114ee30b203ec3fb08e22b3c420806080e301c41fd8073987e1974616407195c619745674025800218bc41c802f052e229400d85bf103a54fa000c025006e000493093291435014e2188a36804b009497d8000809f188c0bb936f0bde02dc9b84025800200945448037146e49845248841009e29ec6f3802d005200640158a5526de0f44535865d00e5013e53788290d8e29ec41088410722013c53a8f4b14d62d1432e8118809f20a432a80be804b5a3453d82971bce0344047808d006e20843718a9314aa0094abd94e108a612b49798a8d14ea19540de949b06b65a44511402594de2a4c53d80d30192208452a858b0ad6070453a8f4b14d6189c244804e8003009400080370097218c0aa4001804a218c0128865004a014c3718009009601f400080371a6e031406c810501ca01c462a40e58742482c223817d079213e429440c59a6e04f4332866316be345411f80a92ad901f6012886500a6012c1d08025000200dc41086e3001201f40bb86230ae6039492380e7099a10f40be88490362059c48d8115231a089c3dc8bd680fb34dc062918d00fa315206cc6e302b20362062cd370dc6002442180f90cca345409e8b5f047e0574151831103b6048c2a3831a80a70094432804b07420584584844710720a5c01280df000200dc4108d3702de014c082839f07922cdc6f689cd12aa03146078ea3186103164108b37139a2554038812f026646342dc83550b1e0d0a038cb37231a03c2029c03718aa0094371800102b20e8441c8297115a2c242238d3702de11dc41081710e8603144e789cd132225540298207076a0b7c1aa80710bd9014e36c8053202a56120b8c0f1100e202402a8d4f1a2a13641da8a7882df11dc332816f079237b45af416fa31e51dc0ed8331248611ec80a899682c30094432802501be000469b816102e205ba062c0550e9e03120b8d18d00fb20842b8807d17d505860008025052e012c5848d37135a111c0b0412f825e2ca20b0c15f0792058409e416f806e31520b0c15f0cca05840b7866516bd05be11f815d0546076477f4161835e06ac7008b5e82bf198c68a409984ee0262086cc530e8a312a07cc663091a06c2025c02510ca012c431802481b31b8c00487651b8e0432025ccef0096036401285ab0dc600240008037091203e42b9813d021b2084b2e80f1189503e66a784890b5616445668c55195a0e440fe86c71b0503660008d3680970094432802510c64824677803718aa0004012804b1a6e12242d580df01b203c46a786630cca182c2c884891b122d7c68a8d87047e4a246408125021a264a06cc001009634dc24485ab01b203c64109019139a0ed44c78955148d036614b802501be20e400080d9073e0f1206cc6630cca009406f8839052e020c3c984890002164430580d9137a362409e8b5f1a2a1f7c27f895a81b326344a986f1076a16da025c02510ca012a056c5910c16506a025c02510c600dc62a80250b561b8c0008037104203640048d371b1202b40728849036223f42448443009503962b98443048902b60568d4e81b30094000883901be0a5c69b8d8901b233346468bdb0e9e0d9c13b950f262608cc6a440d98002009406f8d891a6e02b62c885ab19de15c45f58cad09121d3c03084bf04ee543c69a813d1a2a361c2af858c80e71224410965d14ee18546b6404b981e31ec5e88b2904ee04cc13040338b06189c0254025806e009401980ed00023494a5d807301b2568c057843129be303c60d84630a36546c7954073806e00040198025015a52ec1bd80f900e6255c05789910d8e1bbc37583b3287501f613b807c806700944308cef1aea057c01980370e8e12240784033804a00cc6c180d990760a5c3b0884c808b090401140338dc600cc022815e806700944308cef00020094072803314c60dec0398d8301b2353c3a386c70e363ba206cc6e32aca00f432e826507da0362039c839052e1d8416e88ad00e201cc22887b30f6a036a075c0a904ca04247db40e5800200940af8861006e05840b18d7514c600dc32e80eb02de0154072416f806e1d1c078c0f118a9058e41c829707dd05865318b37050203960728c5482bf0004012803390c234da012c0010066009401b80ad815a12242e64155886231520a7c2770f55041e03389ea80774d0c16284d30b19009601d8033004a000408341398b2219743968439024a180c5ab41198b220ec43964107806e1b8c08a8009020e04e402286e3001200dc4108c2d1a3e3314695856b0d8e34dc12085f3032a008c5b28d1d06be32243d5926d16720ed4232811882731b8c0228c2d1a3e33145eb8d2b0ad609dc3988fd2820f045437180090eca011453186271a3e331468b8d2b092e15ac56b8fb71ff63efa01dc29700660094000803b02ee5384565957b1fc2))) (q (q (ReplayFast.packedGroup 6 0xe4496f843d2b1d03a6412856b1a8e07046ae80e911562d5c1b8818d1a5503a6412860f17ca32944208391289e117496f92251afd0396412856b002220d4a5d80e5022a2f941b3926d037a20fc4208d7f1aba329436988ab074217cc5ab88d11a8e0dc469540e5904a15ac00894bb00f603a41d08449009a17cc13f80e50f261e5448480e70da604a2074c825297615ac912869724da4bfc3ca931e80f752ec0748d950ad601ec34b8795263e49b2074c56b244a0042072d2ff0fbe201c402851c80f715ac97f87df100e210440289bf191a2664907405d8ad601749364011906a52ec0008a03188e2f8c1b3807b2c8a0a5c65088410722212481c926d12161e4c3a1873907a600440c9964080f71f54004876524da374c6de810300f60d22060c7d510cd02163698dfc80af25a44c081c8804b154c1014001a352000450b802510c60572012c02500ae0572036c2e710823f9422d92de80af000437188610c89012e1ad8332804b000434380e5000204140368c5316da03040258c2d004a30fa025c04b187e314c82b8147096630c402b865f0caa306c92d8c3880af314c61f8001063e1f9c4e28985137a015c23186ad0d56181c33592651871015e41089af010a219a025c001063e314c61f882117fe21042148057185a197493685691836012c93892e5033a01ac1a28217169a2b2a02bc42910820c7c6298c3f1042051c259926d0cbe015c60d40c180da04140748bff1a4a2c14000831f18a630fc4108867018222cc0de8c0e81d301b461f8d25160a000418f8c531042210407c4025a9be0092036c10501ca03a4078843107f2048c0008a5f1726057445594410be62e5c0e3806d2a59048e0008a5f028e0efc21881230cbe1954934925b1a01048e000886702d20304455804d1eb622cc14d82e529360e244f9827324e22a8a078c00114be03a4082812302a2369c1fc8b77108203c2091c00114be041407480e5028e048c32f805724d1048e000843114be219c41a8123293622cc1fc814720ae1b8c5bb88410f561b1c92e8ba10eda0eac2f24123a0ae54b40a38da7104209cc5bb8841024649745cb412393ba25bc33590e5038e082c1138737122a15a493440f190422e4c5bb842b052203c44de848d05d22e32074c1050002208452f8d2503f61984074812317f60304a2088b3038e20f4a4d83b503f1048e00081630002297c0fd86611a4a208409789cf139a09cc4c88955024503a60008a5f03f61984692810501ca1b8c074886702d2030415f88b300b6130c1cc848724d103a600081fb1a4a03a40b1c84102c30fe45bb40e981ca0fe44108661109222f44d7897f00022ddc0748b9702c2049492e41618b360ab4303927681d3198441089dd12de212445e81cd144a43941da952d0c4203a20aec00117f5048e5c98225170d041600086e30246314c5b68bbb06ca09c408241238dc60004880812282a31974987412f807a0bb498783f902662bca093cb9b0cba2e4a082c3830209048e1c180c3020b1db478b4025804a303a025cc2d104226bc02589bd05d259b207cc4b324d903960008dee816b09cca4d408581820c92025cb2b10160f82012c489268a15ac49782cf09c1001e0bf8582800300dc0009595006e0094003886102a9001e0128037009600dc00080251a4a52ec2148471000e039c0428037000210a423894bb0b6234940578105240e3d6c1728ff1134a26f41ae80b4800f0e8490580c12486111c072800706f21502072c1d70d7a028c06b40d991f650ca063c2811a6d02f66b7865f1a2101c66b6865f1a1d01966b986551ac901866b9865f1a250176232944e804b009443180f8804b00dc0008025022a01940308123017e01c423780e500ba031c073405d806e000405f81150d8e030443080d90b62041402e883f10122d6c455822d025a13645e4405d817e1b1c41089af0f6e1eac4de8bc904ee017457f80bd16b5048e00080cd01f1031ea6e8747151502f605f8593104226bc4de897f13a241244e689550f6e2f2437f849109061b1c3d585b5017a04940968a3514622abc16481c9061a08dc09380d90cde19b4955826b150d018607c803700020194430806080cb031c03240c598620fec5694065806e000401280c500ca048c0974115822a2ba2097c83b006e000408285b108de208437194dd0eca15ac9038449025e16c423794dd0ad620fc41e8dd316b6039c1168582825f26bc97f926d12fe119411d412388de198432a845716b622ac4334065818a00dc0008025020a16c4237812329ba15ac4108471108227344e889af25fe49b40cd898f218a26f419b836706de119422d8aaf13f62ba448a95d522d601943cc9285043e0a12091c599006e000423786e30cc2195422b8b5b2452219c4f4868d23a6145c2f594430f962ae208ac3fb189504162d8810d0e8a0fec57440c5806e00042d8802508de208437194dd0a6a1d94004862f1baa481c41a802f00fa127422b407d84261e9c0a885c6804b031c0008037018a0094000803700c316c403894dd1a3611c403e884100c230b2012c025018f218407c4025804a0216b228866804b00dc000802529ba16c423780c70b92000401b8821078215ac07c808508e221040cd40858ad61d3c37e8821156a2abc4fd88410722274497f926d218a0dbc232845b2baa513c48a916b0c0e) (ReplayFast.packedGroup 6 0x444318bfb0022218c00880bf00a2481c038c1310df1014606180bf01f60044431805118a9019624b860b10520b0c08c89cd026a04ac36786cd12c221b48ee85dd113a19dc0b5405180a2218c008405181aa004405f8d891b06353c0288cef00ca057c69b4067a51e57ec25784750c95019624b874b1a6e137468a405199de2faca5d930b00ce03941b384970e9634dc305807100a21f2415580651ee64dec0ed903d237d01c669b84cd027a2124936872d11da157c1da94c680cf33bc3a580ef00e22cdc15584331376019c16b40ef93f213345af8d370c1610e2028c6d309fe014416a8307037e507c254830081cb57ec789852881ab004443180d4804f1e54365802681ab004405f92070c4a522a061c865002102fe0008011017b218c6be40718da60442036c8cd01620b8a032c2ab261616ac6c48cef18aa353c6c18d37195a361c10a8acd0e9616441c886cb1335018641f866b17b9015e304866b0179013641f80ee80230134008861c809b0044670804d00222184677404d8022303c0088057009a20945e88ced086e03ec673806529ba17cc63d922519d21e5436582e713ae500c02240578022303c02b80650022018403680fb19cd018632a865d0cbe0182036c06d18f648946ca406d97a210dc412805519da273c4d4816d244a33a2032c01119dd018665c8cd90186331202bc011009b00046714011802201346b988611aea01360088057134e0044026805710c20a9c6d3405781ca013602680010022015c32e886100c20192026c05700020044036865d0cc20184026800100f60ff401e940308ad013602683fd28b6030c01e40619af608c40308d3314e2030c477925d0f6213ecb3c8205218d01b6032948f07fa192202bc01100e2015c00880d5017e218400880011af601b42d880fb048101b6008882517d210dc0788d330c2a35342c880f91b0a20f4036872d195622ac9f240f9800248946bd40f1802203c434692330b6103c62cd8011000235ec0618d4d0b62043c30792251b0a20f49558883084d035606a8ba6810b346c318808481ab0134a4080111b11030e2cd948b0c5e4c9492e88830302052c2bc40578022015c038cc9f18a5015e02b8071002202fe4308ba480db0e4421b882505860ed4036405780e2218402b4085817e092422b815b162d015e0088085104a2fa46b28437107e16c402b86070c2a183c6998d4d116e415c919810f084e599202bcbe9086e20940618d3300ae17cc6558be90722164c41f8437104a0b0c1da806d244a361205ec593107e07ba02bcd4d0cd60d8c6898057017a360202bc66b0b2641a44af896100ad030e061814720ae55c46a6866b0b2a03548348d8101d31d7cacb40d5907e26bc4af40c3907e109c6858a511a25021600088611af501c65d3804d2902219a008c011054e297c0388011054e1974987801100e20a9c042859b1bde0fe44418b04810b1954153956a80e300441538a5f00e2004406a80e50ad64c2c3aa82a70faa0e0c06194bb261e021493686150b0620f46dd88b3045a189a072c2a717f503562b58071261600443aa82a70faa030ca5d926d107e55aa038c01100e20a9c52f407180221d5415387d5000215ac0388def0706030ca5d808514a2160a042cdb9193101c615387d50eda280c6238be32c3e0d9421b8daf24d900460088a5f00e200443ea80011ad211bc04280fb28060114433408597c20d9c0008d690faa34fc07d8d6d1aea1d2c24b80e50c4e298c01e9565004622ac0428d6f06260bec06a40858da62c4c02884ff010a3dc47f382a9073a14ba072ca5114c2516c060c59b285501c60088a5f002200046b48c3f08de01c407d8d6d018235d442085f3192d03065f08c3f086e20944d789bd08de01c413480011ad21d2c06a84331aea35bc3c985f3032a1b4c359407197c200046b480710c4e298c68f80fb06ce34fc0608591086e35b43a5849701d230540728d0881d320f46e58b131add03961b38437104a49b4219855f0f2a16346b740c18b2210dc4128d53107e21243968c1511da0ed468483210122047c299874312c901c66ba8835000235a4038883f108220f46a98c971ade166c1d0849e80e300046b48071298235b2038c437104a1f541b3874b24da294408740118faa00040088a0d173900460388010817b1d7c36895572b2501c632f865d0cc20004038807b017a03a406094c123a613ec346800100f620ec120934708ae02fc0bc8a710fed02f6ab2945b20ae2f2203dcc4716a6349c1fd905715cd01c632e866101ca5304330865d0cbe01ec07280f1020e03e403880bd020a33fa07cc0f901d1041e68b8d2f1a5604163a5810681f3166c992942b030206341ed40f18cc2197491280e481d319540118a5116b503960008649188e2d4c69383fb091e2b9a03dc661240e031c81f848f16bd01360008d7c802315ac060801101f615ac00894bb01ca53146258bbb1fa626f44df89a5133201ec07489af0ffe200498580f1009a17cca3f827f0da61c4c3ca80e681e32eec5ff816d244a313a074c83f10820c9461c8bff0da60e8417b407b81ca2eec2b594c51fa627144c289bf133225844988c4b00f630c43ff88011006183c24b90690d5a137c38a87110bba19cc11c8341127903962b580112976209407287430e9604545f280e911ea17cc0bb8d7f194a)) (q (ReplayFast.packedGroup 6 0x2184599406f80021862033c001299101960a9814700bb0004502403b98c6197463440299042273c4d489c6804f00a43ea922500ba2c4401384ff167e052401d4027a44a31ac27f87d500ba2c4459f8bbf007a16342af9263004e31946318c5b0c1612243a786f11326263449989bd1f8a1f7c13c8c6c80bb01746348c7109fe31ac639800d053e08b40328bef18da31942c7859b0e8a318c099860925062a144ab828b18b101960329249247a071c27f8a4129b216349a180f701b631cc00687c317de1e3417282fd16363162032c66118d201764318c7280a3368c0c38d96809f4c1c7e940458f2a12d2020c00d18e500f613b827117de00dc5b8402da60e10ca015c437050d00a6638886118e5009e0138a131561009e0c292051409008e3dd8082803352d480140118aba224a000c0110046000400c9253001a17e200cc01125f600040068001002200dc011906b265255642fc96890032000444c802280332d143138ada8003008c01380010022285c06f80d301a200b4014801900564984027400180ce00440008a83142e05dc01e8297294a26b489094e0807b00440008a8322820104b438a45007a4c2c6f38045152629ec0298a5514d6185402e404180220064014802d00564dbc0bb92610022034c06880c900a21fcc92a403d805a48cca9d83d0804f00f44328011142e0004541802d01d200440008023007a2a0c8a081850782009c02096870d0a2914985807f13de28dc5448a6f00a6295453589f914ea195c03240278022000454191411e96568497680412d0e2a4c5468a8914de29d452e8a0f004e292201ec03d00cf2184020ca97002100f60088a17002200b4000803d10720a5c54186d10ebe525201ec011007a45045448a8d14de2a4c53d810514a900f600880011505008e8d49595002346a4011886100222fea017c56b2719008e01180111419008e008800108a9004600894810002512c008c023002200bc03896b1002100be05f80118022008c01e802f04d248940bb86f90df6572c1698293064e0c242f98866805f008c01e802f298216c4a6e81151792043c3a585b1244a039c365879525ee138c2748b5b23a6219a017c011004600f4a6094dd022a010468d8631005e0212020c5b10e9611bc2b58ef7244a1be409f812501ce1b146928457107a1e544f592f70cc24bfc4de84e310ce209445a91d3057e11c4280906d187100f6011803d0002311c218825f02ee35ec6b48d0d0ad2197c501801106160f04671858300ce01ec74583bb1b863b1c0d1933f00824aaa033c00119c6311c2188d0d04be500c69381591b8607d2028c353016d00f601180110002097c01e88670be606540d2824106bd00f6000802304be500c6938c47140635ec5a981331ad22d4c11a865d19c6595c2b5955d12fe254c2da880900dd00be0548ded1342001a011c02f2902008a017c0012896008e011802f10c63622017c02300a2530401780af007a218c6a788631b0620a4421930b1a6e0aac3e48cef18aa08546c3813d0b221d2c3658067017a266a01ec02300f2008c017807700a2008c01780af29821be43628863007902f61d78f22815f4894028407990c6353a03bc8631ec90156214843117fd00f69858d3718aa2b3459b81550231008e0118d4d004600bc531930b00a233346188d171a7e1974a608d470e9610c49128d49107a0172011c02f0c4e01440118583007a344c6998d73123233b201ec627021e298c2c18dd12aca530491280551a1e339c69580af090a5282011c023005e189c531930b00220144a608d3318a635cc6c08ced00ee164432e8829092e48946c286cb0df20cd403c8f20804700bc0088051017a211c063803d004620d405488ab24e24b944d0835b05ca489452b8b4d028253343a18c87087a53f427b81c729ce157c3f389bd12061044209865d191102f60178a632616004402894c1244a01546bf8d2b1ada312c057883d027101563138a63261620a437c86c5066a015424b80bd1b96347c61f80ed023101569858055181e33142e68118817b20a49858497020e04146e58f210b22313c03cc3b5075e4c5a017c051149e00ba028c001017a01e40288032818719ac9c64079800235ec0288011005e03142c1800119c635a439080c300f235f2066c83f1119031600080511406160c6718d7b1a8235a4390860f1afa0314061cd4119c61d940048d77092e3eccafd928f24423f043358d5a80a3014405fc001017901460008d7b00020044017805119c635a46a0856b0c1e099405f8627018620e414b810a818700046a08d6919c6183c00480eb092e35da05fc0011ad20044054814703320cfc9449571041e1e440e385a9176e1f641638d5a80a300045018ce31ad235043078d7b0ad6014431380bf018a030a05fc60f0eca002405f8fbf092e3c4c7db4051800235a46718d410c1e280c2b58d7d00a20316b228257115201be9398b5280a300046be8011005e014441a833f06fa01bc0188360817f02fc69140c39ad62d546a18c491a5215ac1b840bf969e0dc462140519ad235046718d77020a35e2017d6b100a200bca60810f0b0618bc29a94dd018a16c42378115020a125c0738b131f6100be0088051017e02a44338835019a00bc912899c817f01443178535291602160ad824908de04b404285011d290146000825e8023) (ReplayFast.packedGroup 6 0x1045c64071833601c20cbc1970fa206620fdc041172507d61f88c58814f225405341f39eba049a077c0ef1b0d07c624e807681df00340778c4e83df27c409341038b36049a03ed25d024d001e93892e505ea01f46f686bb02061fec00341eda2463b7440c95ae83cb138c0f1c64b024d07869f8812682d305a45d241df8d360d5a0ecc00128d1075e1d688630261074e1d681308397182c03b41c98c0e238c03b41c5907e16540e58829208504b60968d7c83870d6403b41c1904a10c44e841bfa50e049a096c00d025906f641082b2837725244d741b39af614ac98441098212153468241b194a201720cdc0410335063e444818e835f121c03b41a5873606920c3c74f00ed049e0c38126835b0ac403b41ab83ea01da0d2d27f00b9064e21980de820304043b4418b891201da0bac3c725e905be186819282cf16441b64163831630fa0a2c00d01fb530403740f7813e41bc10640c7874e1c0a061c7d900b9002e04f8153054a14bc00580fd2849020617c832b01120274051816f03ae03da02dc11729dd0066431801880af00340b3401980b60064040863300ae069401d800d261620d46318027106202dc365883d106620d46328591104e06b4901913718b1020641880b7007620d4419881300b6318c6348c6518be0204635886118e21bd43a18a7318b50206419883518ca20c405b82cd07e5016e1f88056805f121403b4019803201dc4198057106202dc0d2800d261620d4413805b10c200ba02dd09f13f200ec3a5805b1a7e31a46b78497071e2b0a02dd09f13f2016c6328d49071e058a02dc56b020a34bc0618d60805f36146b98c711a9a3594365838f03e1006641880b7034a20cc00c802f0c4e2c4c4308d4d1aca33b46b98497102619ac0ba84e302fe3ed2017c0191066015c41880b7001a4c2c41a802f1ae631c46a68d7b1aca0e3c36381f119d900be017883313f2015c41880b7034a00ec41a882710261eb4534862700b61e247e784e32bf6051424b80c71b963d047dc8c69010235a20a2cc651a7635041c7883f09e1031e24b817520a2372c7a08d5b18ce02063848489071e0f32017c057106202dc006930b106a20cc0638d1718c63474693838f0d8e07c402d40199066015c41880b7034a00349858835005e031c68b8c631a3a0e3c00c8d270d8e07c46624019818e345c68e866b0faa189c662871d162615ac7da80191f6100be419800d00fe0034088803b106202dc040802f244a356a017c831016e069401d866b005e01da040c1c500ed015e0be8831016e069401d800d261620cc61f8c31185a218406f9461188e01ec1668c1b028a2eec1878c4f010230e4a5d8056828b20c405b8833001a30c462382cd183628dc41a8bef104e06bc0d8855f1bda06ac4ab8145250506ae02281ab189d05160068b0d146e25b44c181451872055c6928325139d06c60068831016e20cc61882cd1836204c0d8895713064a0c3568125044e4a2411a8b0c836321dc02287df2cce313a0d7cbff072621042c886c7059a4c8c1268c1b142226f41744027804e31ba0d6cc651622164421c41ab90264f642e588948353003408841a59066298a0cfc83f0cb626ba011c831004506764318110833700dc0068ba682cb20a40b24199800227920cbc763272201ba0cac00d0109064e0c993ca82d705ac849419382d621b20c7c16b111d06360dd805c831701dc60189f6830f00346b3418590c630fa0bfc8570f1105f6006806e82f3153c06d417798362c340498bba82eb19ac7e685951052125c307896a82d705ac1f88a35006e010450a41718e9601da0b7d243075203da0b5c001147d05a601b80de82cf218406f40a58a5214cc052815282c71b2c8be813c825b04b462340078152001c6f6415fa0ae01720aed40300b9056e01a87772c7d05563a4820c82a7023c1794151907e28820a7c73b083d039e0ed80e682931b1c0a7414588b2499a0a0c003110904fe0008b1080830fe4020413d8e9627aa09cc0010bbd04c60008b32825f0004a38412d800250f2095c6572b0d04a60008fe880071ef400141278002355a091c03b07790476046811c8243168c300411f8002516208cc569024104563659304815b1d3c0564113808a273a031c9b700c626ea088c00111ed043606f83ad006e01045d2410b9ae649cc5ae41078002042c0838b72821700dc5fb83f118ad041e1fa8c5681f71a845df40f98ace146c24393410a4903de021867c81d303a45df40f181062fba077c3f1000231ba075c001184d01061fa804081d300f463540a7865a0c9c05382f50069039e3cf8424808300040208bee80cf061402e4027804e319a02ec06700b9037e00093c281ab218c01d40d190421d4a064c5931391031e0008c6107e20fd46118037171d03163198510817302e420394e680e7076c380403b800200ec1f88073006e0fd409340bf8d960512034d2e500d24a240f38113244a022c05f94ed023502fe938834500d2079c91281db169101a66f680bf047e01a411e80a9000d02fe03480bf006e1cda05fd6b100d20a7402e40b7800202dc8b040bd8b2a0db205bc00d1b0502be335865513ba4c744b7822717f1019e01b8066810b00045874083962204cc631407f8002493c618407b821a311a03cc4cb00ef01dc6078001177101de0008c5b006e0fd45c340718002)))) (q (q (ReplayFast.packedGroup 6 0x539c05b8b5101da071467f412990c221ca040c0fd010203ba07ec0fd02520e6c08d412981fa0ee408dc1d700990456211941505ca519c02640fd80e2219a010d01d01fa00840948197203a013491280ef00d202dc1558d15107a045432c823e804304a40cb8021028a0904433817d0d7205cc106809d01b60bc40fe811a8253489480e819701de0134431824300d22d4441e812901be03aca6084e9016e08fc999418984420622121c14529b609060a28b35024d03b6412883d16a2090408a89a9134a273c4de80870fc603b2120c79501bd08fe4d181c0842705141094025819e034c012423b83961cb211bc041174e00dc098418b831604b2118c1ff0985085e8268d7283ff061c06f41cd8a3e07fa0c1c1030b8105e62a5805e82d3040c0f1406da15201040b48c3f161a085c02c823503062ffc03681cd177628dc41f883d18aa313c43082310386037c0bc81e306ce2064082878f0f120d4417f80430f421e9401a406d961a30fc02c8bbb15ea012460d817706fe22e445e88771092010462a8b6d10c2037c1b38569094602c43a1806d1b31085e61f80591776071c10b883f107a3154627886101be0d9c1188c1b02ee15a4119c0b11b72504c6cc42318386084a10bcb0d193e037c0e6cc3f0436085c9394169993e05a20c1cb0d00b22eec57a80491082060c4248917117a31544208401187e08d4430821501be306c3dc8367081a102c1bf414d90c630fc43080df0cd208040358fe280b301345ff88410092284462a90a91092242c586818312fe30fc0a68059037e30c40e68669044656a20e6cc55029a42a40268bff1082012450888611092242c06f8b0d030630fc11a8059037e25fc093810300d6086c3564059809a2ffc58681cd00b105360268bff1082012450888491216071c02cc059029901de25d8076845b11fc03b4229891601da112c49700ed088e30780768443185403b41278c9a049a109c64f024d0776328812683b7194c09341c389fe049a0d6c505024d06ae2838126834f13ec093417d8d06049a0bdc68f024d05e60ee8126828b076c09341058b4e049a073c5a1024d03364308348814f1984053408b811605e2057c83f015d032632a80cc8183195c06440ad904205ea053c43528a9028689182b680e72104165404d98aa28dc060804d00e61a348e98369209613ec053817c80e731540608863009a028443080df00e60c9498580ad161a30fc03581f0815b31540608863009a028401d8c2d10c2037c03980ef00d253ac0968c31015a01da026cc5510c6049c02694df024e31544318c3f10c2037c073821b161a3154026930b10c630fc039832524e5039e093804d185a164c62a80c110c630fc32a886101be01cc0778069025a4bac03b404d98aa218c61f886100e603bc06f815d186201dc08280b72736315443080df0182218c61f80770ad60574618860f0cd616546b184e314062cfc02640c180e603bc62a886101be306c10980e7140642a461f85690182049c274814502ba30c4a5385950cd6181c3a9805d135634920a2cc1b01de049c0e18c2c818331548548c3f183601cc19280c102ba53ac0d58c2c818342a40738c5510c203040a28032818330c48548c3f01ce04b460d8c5510c2037c0608c2d2cda3072060cc5510c242a461f80e71406306c06f8073064a166c0608b0d145a14da0a2cc1b00e603bc274812709c642a461f80e714063154109886101be0c948789221161a19a4692813d846a1f92073cc5501ce051405b40e79836315443080df00e60c9407781a7185a42a461f81c3024e04f49998ff109c60b9407381ab961a34940d5413d80e603bc62a886101be42a461f89a5137a04f403b41a798aa218406f807301de05744318c31187e041403b407380e6055e9128a0280e731540d68c1b0426055c3c98a3710c2037c0398127107e1e040d389af137a4894065cc1b10c2037c03d80cb030906b61418c5482af28dc62a886101be01cc3c080b7034e14fc0968283024e20fc60d8213035901ce0ab8072843715ac03b421780ee30fc30394df0c1e46bc6184215842a0c2c61f8a37043e085c10d421f809200ec32a8303024d086e10d8a0303624c2a10dc0df17fe10b44208c3f135e26f403b94c52955085e10a830b0ab21d0c06f8bff085a210461f80770ad60d9c936939b1405085606f830b2a4a2ffc61f80f500ee0004a5589bd256e2fba109c65f0309082ea6080b6834f34940408c54829b00045f740f98cb20e1207ac077293e1d3c09640b190c200345868177046a02c44ef914f1cd9035e3af817c81230dcc0be407381ae4ca403993d901ea02442e5955301b502460a680490122489409686d9016e03e403b4199826606061d68084829f071c0fc414d829a066460d414d875a03aa024c05d0302053c0a68049024d053632d8001162206040a78493029a0fc45864199806e066209fc3f1027d06060008181034e199450341a794ce06060208181006e2c343328c2c83032bcc3328b92829f053c6ba866116bd053e006820a81432184050815d0b360b040c083a705ea069c0a740a189f659e491080a120063dba0c0cf4b0301082e582800107e204443308b10841308d457d420780822dda026cc3f18622c34307804c840707645dd42018d1a049a0c6d1c7031907fe60d827717a507f61d483188333) (q (ReplayFast.packedGroup 6 0x4c003801100ea20fc431803b001a4c2c00b89dd12de19040e38423084a206c429878a8027001c00694bb000e004403a883f10c600ec006930b002e1d4c4ee866912de19040e3801300b61b7c3c486f90015007e29480f70b15002e3c9801f0062001c431801705fe44b404682e5002201d4001803b001a4c2c000886100de006c005804280b70034008930b000e01d4431803b0ea619a441f89dd12de19040e38013225a023400b805b10361ddc3c487c1018605ca02dc00d00224c2c003807510c600ec3a98669107e27744b78641038e004c4d78917139e21dc4e88003016e000400b8861084210f485a923f0f1204b4362803300a704b405b93c3015a014c07489cb1775014e9fd87b90d463f4a019cd7317c230fc13b80ac804b2fa405d92fe803720fc4e7887713a202dc430800d025a032c13e8bbf01d21c7c63840138022006400080031f9e001c431801705fe44b4046886128221e1c42f84170ef600cc02f8179004a004c43a801b244a1d9c391403389f203dc06d401b80be033c066801310ea0b62009c05b2035000e4318011007600349858019000e005cb25829f2976138c01980750ea619a40018871082e1dea001c007002200cc03a800d10c6005ca5d886100264c2c01d883f139e26444ee8947053e138c8c2964b0032014c001883f13ba25bc32081c705fe1eec36c801b0eee028413d881f0e76045ca44823d1fb101d62c981948037006c001883f13ba25bc3a986410cd2071c438817302020292029c12d09c600ec02f88970e86043c0ac81cd0de100ce0038863002e2184009829f002205140e181bf006500fe13d803510aa07ba009c00710c6005c06b91a0802300040038863002e218400680112c9620c414f87bb00265a142399015023a16649144013800e005c009883f297604b401f8bbb01be30fc32a95b9137a061c023c21b1fa500fe003812d05ca005c009803f025e20fc32a802b06ce519201fc00703b10046003801103b200444318007002e000401f9225025900fe05b8007002e004c00694bb10c209dc0af803f0caa04ba01fc6c7104a20fc05689d118e205446a64013ab02051408181dd018e48a40d587cc8023057c006800117de218c61f8007177602dca5d801718620044063801310aa42d412e81f30caa16543358021247e138cafd87531b9a376c3868db08043195441f80b71056218400680df06ce28c40968a0300f61b1c99186ff015a03441e18433072e0e5423680470a8608e4115879b02d5004e0038863002e0034a5d8c3f18620044210881d285500460e38145107e1954872896f02ae2772003c0010022004c003841b25c9001e00880fd0026213c42a88630152112c040800d004204b40f3820f2122001c0af803b00a600fc96d81b5026e050cae6812102b5014e364883d00a600a201fc1df03cd001e00980fd10c600fcac08006807f00fc00980a9041e04940f380fd0022218c2258081107a00340ef8053024500fe00981e7044e02a4107801101fa213c431843d010220f4006804d01a64b6c0a38137028600ec0ad822f082e4cc41ad83b6802701d401f801320b20172009c07502be03f404580870cd2008409680810d9220f4006804d1042071c0a28b51002633fc0e084e90c7d00fe03a815f0116021c07e8011010200340268021025a0224364800d104200fc0bd408981fa560422580c280eb03f4008808b010e19a42258021025a020441e800d009a21844108075028a06fc0bd8089041a089c02e87d914f6014c5a28a58811302244da408b81fa003408d408781fa003402681d701fa02043b7800d009a21840108075028a049c10981ef020a023c0ad850b02e621d40c892da80eb04b4075812f09d2037c218883d104206bc99a403f80fe004e5a8883d0b2a004c2748431139a1d4c1b6866b18d1004e62f882d27a10046a5e808101fa0034026801105ca0bc4048832310c6021c04e80750cd202e401f81c7028a10c400980f919f500fe07e80110122218ca5e82e505e20c8c043809d00ea02e401d8861004204b404086c9001a013441080a301161a442188115112a13a401f80b5171902e604080fd001a0134010812d02be022c0a280a382f6055204ec01105ca0bc4048808701fa0084040800d009a205c41984210146051203ac01105ca0bc4048808701fa01d442f408781fa2184431835b297a008409680810d92003400380190076027442f87930ef227544d28087137a061c3f0409d813a079c1468dec813b03fc05c4091a4e2004417882e5297a020407e800d009a008409680750122028c0a28421103a049c0bd80db013a030c10640a3825a0b940eb808b96a210c4364883d104227344f984e9011502460af886323ee00ec100843107e227cc2748c5e8117317c05e8cfe80eb008409680810d92004417287930ef2268c41e80fd001a013443188510116108440e8075024d022e07e8863004204b404086c90ef2268c41e800d009a051403acb5103810046193841f102e108ca7481fd297a03f400890df068e0b4444a82a525ca0cac3e280a301e608140c6885e802303f4430886306b6107c40d8817071a108c0a294bd004204b404086c9107a00340268821012204a444a83790022217c3e3855700ea02dca738b5101da344c21881128023071c430800d0cd2022c2aa80110c76) (ReplayFast.packedGroup 6 0x8442089cd0d9200a40158bbf02ce005a015c84106ce0b9c01540298d92210400880d5075a0084014800280770eb40108825108227444d189cf000605b43658165002e01a4022812c802f2efc07d8bdb002e01ca017c1f5002300bc005801117fd00be0cd802f215200ea017cbef087e0084985884113a201cc86281c71fa20b940178c550006079c9988227009500be5dd802f10c608da017c40100e204c410a8002804b04cc09f401f90c6020200cc00d023d005e0e381be800701d402b808d002e057434e800d0006100402a884110c2160c00c8c310446007c081802509c64054017897f05d608d4a158b0c805f15a432f815d0d3a25044d789c31b9e372403b862f00fa06dc6c54025802e01d400680030802015434e8057011a057400c8c31003e040c11188610b0615a442081e303ba19a45ee8dcf0c5e3a7403e401f844615a403084050cd61654a5387ff01de3f8c2718981053e258405b82250bad006603a8057011a0034001840100aa2104412801901ea046200cc00d0006100402a807510820234412801702ba015c03f822308ca0c5a00bc00d0006100402a884100ea1a74985803b13ba261402b8019183630b40128017005e163c0a681e526690066001800d2616100402a80750d3a00ec02b8861021e006407780eb010a21044e890c5139a25544e78945002e0884017831717ba068c15793350a4a3ba4595821901c219a409a84e309ce19fc2c7897303b622240e381d50129006600680eb244a01d434e8861021e160c006800308020154420930b00ae04b40ac81871f4a4cd42508764800f21041c8809880070034431811100ae001c04e800d0006002c57a804900a2273c47489dd1176007c04681d9027e024c00c4051813a002c001800d104a0144586401f90c2003406f801f1835014634e81e910c200344128bbb01be05dc0b18367046a02c40284075801a067200cc36728f2029a003c00d0122218c005800310c200340038bbb01be05dc61f816306ce08ca003c863001a0444005813f0006076402b808d000e04b413b8093107a03bc403884506ce134406e88eb27f6251c2508380800f20f491280ee80070034001800718fa2ffc0b0800d00aa2ffc412886101de20f443181070cbe273c43b8cab0ad2006405b81710e1d0066006805510c2218c0838cab01de5304096865f035e061c261400781de006403a800102ba003402b807f001a01340038431104a012441e8a0713ba25bc1f88c5f010e13a47e68863025d021e0068863022207e409e81c70cd2078203ac01901de04940ae8007001a01342188049104a20f443089dd12de26140468863010e01d403f408782ba2d746b981c9030613a410b4075800e00340268431009220f441289dd011a218c4b78075010e13a42ca8fcd155607ac5a54087824a01f203ac007001a01342188049107a20944ee8985011a218c09281110ad20bac064808880330004003800d009a10c4412804901de20f404f886313ba256400c8861011a06a40438c8300ea299c9418a0707e231c4632853701ce08045684075800e003403a804c810f20f40038863035200340268431104a01244ee89591176021c0cc813e810f001c006804d14ce4a0c1f88b1118ca0ddc0738201010d027e431808d035200340268431002e0212046c00d01d5000e04e886300061e04912812d00ae4fec046409d801a02465ff808f800207d2046c12d0f0202dc006886101be03ac08893d906b6128c4de898d04aa0684042408ba02a14a408485828113040ca1c4087838e076a040d01d026101d61f880f080bf30b401b81fa80b7066c0ae8c2d161a4c2c036866918aa1a241008c3f107e0884234405390c209dc10a4043977e09bc5b8403f8b1e040c33586550ea500c65dd886304290096616866329be00bc595402180aa001ca5d401f9a4a2c3403686690279006e0b88432802f00bc0c44013822219ac03f4011806e081a005c003000231cc1f881a518a900165f0821b17d1000e003886110c6005c0088003028a031c0df80050016070c0d68013011e00fc0b988750b121f64912862b0165004e89682b88017051410981dd10aa3132002c10503560772001c007002201d400188630076003498580190002005c00984e30062008440e881b074e1e243c7969d0f260b9400f801b00160014298401f800e2184431800d00224c2c01d883f002e004c271802110361e3c01887890f26017c0008003083a00943e08019103a5a7400f8043107e0034985803b135e25fc4308583021e4aac35386371dae117c76d404384420652012c00d2616218c01d88610f1e0b943c4879300ea0a543b8852f244a006a010c00710c6005c018801309c6004403a883f000600ec006930b0002273c4d789d110ee245c0128421087a214c41f80b710c2003491f8789025a1b1401993c300a602b4074827d00422eea012c83f00620034008930b10c600ec4ee896f000e005c02d82ff2ace004c27180750032071c945863d0cd2217c0218025013e14c202fcd73005a2f82012c00700020034008930b10c600ec00180750062016c1728019002e0bfc945883f13ba25bc0e3863d0cd2217c3c9801b0f06001c4308863001a0044985803b0dea1d0c0c9802480b7004c271800710c6005c3c68853083d00c6003800d2975004e003800d2976))) (q (q (ReplayFast.packedGroup 5 0x96172802480272064001800b10c2009c00984e30a621e24294809b0f82162a009c01102062084024800d1a4a163c0ae80130ea5009e006800300160124008815d10c2040c41f807f0b3e20646928821014200543dd84e3016e00fc019400580220084081883f0b3e2064430800d0006002c6928049025a20840ae80272246218c45f801d05fe2744050964b0f1e41243c9800909c6085c2198004804f00442e380110042167408180030016052c01380cf0156005456e8532804f000c0628014804b20744a14021802216fc430800300160044312801b1dba171409d814b054200541d3815280370044312860710c200340058049025a2084077883d037625fc4de811101be086c35681871fa60822002c00525fd005e0e18168802301c4086801b03a60084008801b104a005c3b78049000600041f8813f0106009c41f82b312aa04ac912818a8043060400dc05f0022006c58680370271006e0cd84351046005c008804900e201640368bbb0cd2009462a800300b630c42c8801b0042229c0cf88052152070c61f806b053e56a44c0898912c2246c91285db0f7204b403d83c7000200f497140218022208c02c805b186216445dd806d0cd2245c4af87b900020084078402590460044036866900b630c48548c3f00d61dd200bc011009203bc41e8237001a349400b8c2d00b630c411d823701de00440068017161a3494616930b00b2016c6188591177601b43348049175a257c48b800101e2006c3dc8021839605d200dc00d046a061200bc237001a021411b8011001a4c2c077883d002e16442c98863003604fc03f812f029e06fa00dc0110049005e0088025002d006622483a101de591405b838b017d005e11b800d01de20f400880491a4a0b0c431801880230004005801700e200440eb8866802f0044038946500220eb40428011104a0eb4010802f108203544e788e913a2268c00b801b00520fc45df82e7005626da014c00300d200a4096402b861605b4074820b0085006e0088825075a008442080d5109223f44e788e913a243144d789bd0006144c0f480ef07e228ec00d82e5163645ac0e3821d088200ac01d8bbf01d20d9c13a831d0da6013c01680e3012e14f40c7403b81aa20941d68021108227744ac89d12092000c0608863023d00ae13089b7024a100c5df401b800621041d68021104a273c47489af137a592c05b801b015a04b40348bbf02e2018a00dc82525ca2efc07489070f26006a00bc0110006005c1f88026802f218c017884100220eb4010882501aa26bc4de8003007602dc00b812d00d21b441f88c69177e086c0274017802200bc06a8825075a) (ReplayFast.packedGroup 4 0x340028055002204b4410876f003604441118065015d006e0018011000a040c52b4019801a00140088861025a05740fb801501de00640ff8203001a000c4308053261226344de810d008e04ba00cc00503ae005200bc0050022057400b81f701de1a5c431800d0222001400a8049001a01540968821044600640c3821b29ca08249554019825a2084024800d000a015443089cf132208c40d980790215005e096800d000a218c4108059000204bc1f8822318b2210400d4015800621840068030800b01740028013801a002e008815d00fd0016002801f00160034026801301de005409688211a4a012441e89cd0d92005c1b680190446000400dc86118e207c45884019801a002c692804910c220846b98c6907f200645cd401780062184008815d003e022c76e800d0b1e16542e2806f0276052c0e8846b006a069c3eb4015801a34940968821009220f44e78861016e011406f401380060a0c002c00d0006002c692804900222184096882102ba00144138831016e004c43180150c0e005c41f807f13a200cc112859512ba3a7a00bc813038605fc00b401598020042009c0050022205400d85be800b00340058d25009204b40088021000a189400980ef002a138c01289f2802b04b400980110006002c013801d0029009e40e86f32909)) (q (ReplayFast.packedGroup 3 0xc0984001802206c411b812d10c2001400987650012001c00580110006057407280b7001a0154430882100020104033805d021a01fc0078225002a012402c813f07220894020800110821b1c41081bd039e0fc44e787ab1fd626641168229147621dc136859702de1c5200ac30b0a2602a40a38e810422148c01c81b91c69002e002809c800f001400a808f10c2003406f8005002a004c05b812d001a2184005800900aa080c1c8884110520044001822510c209dc003805d01b213242c781250f2a56bc077812f03da087c0a44013802620c4008800310c2057400b8019003603bc0a080230eda0b4c938401b90c6) (ReplayFast.packedGroup 0 0x19b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47066 : (runProg 6 (evenMask 217) (s47066,get4 s47066 0) p47066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h79 h82 h94 h96 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s47066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2935 57),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z679,(R Z4048 u63 63),Z679,Z679⟩,⟨Z1447,(R Z5339 u63 63),Z1447,Z1447⟩,⟨Z2239,Z6780,Z2239,Z2239⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3355,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z921,(R (R Z4687 u60 60) u124 124),Z921,Z921⟩,⟨Z1717,Z5545,Z1717,Z1717⟩,⟨Z2428,Z7020,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z369 71),Z3589,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1070,Z4942,Z1070,Z1070⟩,⟨Z1908,Z5725,Z1908,Z1908⟩,⟨Z2619,Z7459,Z2619,Z2619⟩⟩,⟨⟨(R Z544 u79 79),Z3760,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1229 u96 96),(R Z5133 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2076,(R (R Z5866 u60 60) u124 124),Z2076,Z2076⟩,⟨Z2757,(R Z7775 u98 98),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u62 (R u57 Z2970 57) 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),(R (R Z4246 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5374,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2272,(R Z6848 u98 98),Z2272,Z2272⟩⟩,⟨⟨Z289,Z3427,Z289,Z289⟩,⟨Z967,Z4745,Z967,Z967⟩,⟨Z1790,(R (R Z5575 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2461,Z7164,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z431 65),Z3635,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1102 u54 54),(R Z4992 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z1948 u54 54),(R Z5773 u63 63),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2646,(R Z7548 u82 82),Z2646,Z2646⟩⟩,⟨⟨Z564,Z3800,Z564,Z564⟩,⟨(R u121 Z1274 121),(R (R Z5185 u60 60) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6257,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2847 u63 63),(R Z7808 u98 98),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 (R u57 Z3131 57) 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z799,(R (R Z4364 u60 60) u124 124),Z799,Z799⟩,⟨(R u32 Z1555 32),(R Z5402 u63 63),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2320,Z6879,Z2320,Z2320⟩⟩,⟨⟨(R u7 Z314 7),Z3470,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z983,(R (R (R Z4847 u60 60) u100 100) u124 124),Z983,Z983⟩,⟨Z1825,(R Z5667 u100 100),Z1825,Z1825⟩,⟨(R u128 Z2500 128),Z7263,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z476,Z3672,Z476,Z476⟩,⟨(R u7 Z1148 7),Z5031,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R (R Z5805 u60 60) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2665,Z7614,Z2665,Z2665⟩⟩,⟨⟨(R Z596 u92 92),Z3829,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1341,(R Z5221 u63 63),Z1341,Z1341⟩,⟨(R (R Z2185 u110 110) u122 122),Z6587,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2865,Z7846,Z2865,Z2865⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R u126 Z3292 126) 128),Z141,Z141⟩,⟨(R u65 Z853 65),Z4566,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5466,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u62 Z2364 62),Z6899,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z336 7),Z3524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1021 u92 92),Z4886,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1844,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1844,Z1844⟩,⟨(R u121 Z2551 121),Z7369,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z492,Z3719,Z492,Z492⟩,⟨(R u32 Z1193 32),(R Z5061 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2036,(R (R Z5833 u60 60) u124 124),Z2036,Z2036⟩,⟨Z2699,Z7686,Z2699,Z2699⟩⟩,⟨⟨(R Z647 u79 79),Z3875,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1386,(R (R Z5296 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2219,Z6716,Z2219,Z2219⟩,(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2943 57),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z699 u94 94),Z4098,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1459,(R Z5356 u100 100),Z1459,Z1459⟩,⟨Z2243,Z6788,Z2243,Z2243⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3373,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z941,(R (R Z4704 u60 60) u124 124),Z941,Z941⟩,⟨Z1726,(R (R Z5549 u60 60) u124 124),Z1726,Z1726⟩,⟨Z2433,Z7065,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z389 1),Z3595,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1075,Z4946,Z1075,Z1075⟩,⟨Z1919,(R (R Z5736 u60 60) u124 124),Z1919,Z1919⟩,⟨Z2626,(R Z7464 u98 98),Z2626,Z2626⟩⟩,⟨⟨(R u28 Z549 28),Z3764,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1233 u96 96),Z5138,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2080,(R (R (R Z5872 u60 60) u63 63) u124 124),Z2080,Z2080⟩,⟨(R (R Z2766 u118 118) u125 125),Z7787,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3032 57),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z762,Z4274,Z762,Z762⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5378,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2290 u100 100),(R Z6856 u98 98),(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨Z293,Z3443,Z293,Z293⟩,⟨Z971,(R (R Z4782 u60 60) u124 124),Z971,Z971⟩,⟨Z1808,(R Z5583 u63 63),Z1808,Z1808⟩,⟨(R Z2477 u64 64),Z7179,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z447,Z3647,Z447,Z447⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5000 u60 60) u100 100) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5778 u63 63),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2651,(R Z7564 u82 82),Z2651,Z2651⟩⟩,⟨⟨Z574,Z3806,Z574,Z574⟩,⟨(R u121 Z1280 121),Z5194,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6333,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2851 u63 63),(R Z7813 u98 98),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u62 (R Z3194 u54 54) 62) u64 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R (R Z4416 u60 60) u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1592,(R Z5407 u63 63),Z1592,Z1592⟩,⟨Z2339,Z6886,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z318 71),Z3489,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z987 28),(R (R Z4857 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1829,(R Z5674 u100 100),Z1829,Z1829⟩,⟨(R u57 Z2512 57),(R Z7270 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,⟨(R u71 Z1163 71),Z5038,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R (R Z5812 u60 60) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2670,(R Z7652 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z602,Z3835,Z602,Z602⟩,⟨(R u28 Z1348 28),(R Z5234 u63 63),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2189,Z6633,Z2189,Z2189⟩,Z2872⟩⟩,⟨⟨⟨Z164,Z3317,Z164,Z164⟩,⟨Z868,(R (R Z4582 u60 60) u124 124),Z868,Z868⟩,⟨Z1659,(R (R Z5492 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2401,(R Z6938 u98 98),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z341 7),Z3531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1044,(R (R Z4896 u60 60) u124 124),Z1044,Z1044⟩,⟨Z1879,(R (R (R Z5703 u60 60) u100 100) u124 124),Z1879,Z1879⟩,⟨Z2576,Z7421,Z2576,Z2576⟩⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,⟨Z1198,Z5067,Z1198,Z1198⟩,⟨Z2044,(R (R Z5841 u60 60) u124 124),Z2044,Z2044⟩,⟨(R Z2715 u100 100),(R Z7705 u98 98),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z652,Z3879,Z652,Z652⟩,⟨(R Z1390 u92 92),(R (R Z5310 u60 60) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2223,Z6731,Z2223,Z2223⟩,(R u128 Z2909 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2948 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4126,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1470,(R (R Z5362 u63 63) u100 100),Z1470,Z1470⟩,⟨Z2249,(R Z6795 u82 82),Z2249,Z2249⟩⟩,⟨⟨Z247,Z3385,Z247,Z247⟩,⟨Z947,(R (R Z4722 u60 60) u124 124),Z947,Z947⟩,⟨Z1732,(R (R Z5564 u60 60) u124 124),Z1732,Z1732⟩,⟨Z2444,Z7075,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z415 65),Z3611,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1079,(R (R Z4964 u60 60) u124 124),Z1079,Z1079⟩,⟨Z1923,(R (R Z5748 u60 60) u124 124),Z1923,Z1923⟩,⟨Z2634,(R Z7490 u82 82),Z2634,Z2634⟩⟩,⟨⟨Z553,Z3780,Z553,Z553⟩,⟨(R u57 Z1242 57),Z5151,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6041,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2771 u125 125),Z7793,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3055 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,(R (R Z4305 u60 60) u124 124),Z771,Z771⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5388 u60 60) u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6864,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨Z297,Z3449,Z297,Z297⟩,⟨(R u28 Z975 28),(R (R Z4811 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1816 u100 100),(R Z5655 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u128 Z2486 128),Z7225,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z456,Z3654,Z456,Z456⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5785 u63 63),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2657,Z7586,Z2657,Z2657⟩⟩,⟨⟨Z581,Z3821,Z581,Z581⟩,⟨(R u28 Z1291 28),Z5200,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2154,Z6437,Z2154,Z2154⟩,⟨Z2855,Z7823,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3245 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R Z4500 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5414 u63 63),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6890,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3501,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1002,Z4869,Z1002,Z1002⟩,⟨Z1833,(R Z5680 u100 100),Z1833,Z1833⟩,⟨(R u121 Z2535 121),Z7298,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨(R u71 Z1171 71),Z5044,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5819,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2679,Z7659,Z2679,Z2679⟩⟩,⟨⟨Z620,Z3841,Z620,Z620⟩,⟨Z1358,(R (R (R Z5256 u60 60) u100 100) u124 124),Z1358,Z1358⟩,⟨Z2200,Z6675,Z2200,Z2200⟩,Z2876⟩⟩,⟨⟨⟨Z181,Z3322,Z181,Z181⟩,⟨Z877,(R Z4619 u63 63),Z877,Z877⟩,⟨(R u1 Z1674 1),(R (R Z5506 u60 60) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2406,Z6980,Z2406,Z2406⟩⟩,⟨⟨(R u71 Z361 71),Z3546,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,(R (R (R Z4903 u60 60) u63 63) u124 124),Z1051,Z1051⟩,⟨Z1895,Z5708,Z1895,Z1895⟩,⟨(R Z2586 u54 54),Z7440,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z518,Z3750,Z518,Z518⟩,⟨Z1205,(R (R Z5100 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2052,(R Z5849 u63 63),Z2052,Z2052⟩,⟨Z2731,Z7714,Z2731,Z2731⟩⟩,⟨⟨Z657,Z3974,Z657,Z657⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5328 u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2230,Z6749,Z2230,Z2230⟩,(R u128 Z2913 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2961 121),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R Z4187 u63 63),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,Z5370,Z1485,Z1485⟩,⟨Z2257,Z6827,Z2257,Z2257⟩⟩,⟨⟨Z270,Z3410,Z270,Z270⟩,⟨Z958,Z4735,Z958,Z958⟩,⟨Z1779,(R Z5571 u63 63),Z1779,Z1779⟩,⟨(R Z2452 u79 79),Z7106,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z424 65),Z3616,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨Z1931,Z5761,Z1931,Z1931⟩,⟨Z2642,(R (R Z7531 u82 82) u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u28 Z558 28),Z3787,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1265 121),Z5173,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6059,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2831,(R Z7799 u98 98),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3059 121),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z778 32),(R Z4322 u100 100),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u62 Z1519 62),(R (R Z5395 u60 60) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2313,Z6872,Z2313,Z2313⟩⟩,⟨⟨(R u7 Z306 7),Z3455,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z979 28),(R Z4838 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1821,(R (R (R Z5661 u60 60) u100 100) u124 124),Z1821,Z1821⟩,⟨(R u128 Z2490 128),(R Z7257 u98 98),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z469,Z3665,Z469,Z469⟩,⟨(R u7 Z1141 7),(R (R Z5019 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5792,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2661,Z7603,Z2661,Z2661⟩⟩,⟨⟨Z590,Z3825,Z590,Z590⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5205,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2161,Z6515,Z2161,Z2161⟩,⟨Z2860,Z7829,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3255,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),Z4516,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1608 32),(R (R Z5429 u60 60) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u62 Z2356 62),Z6895,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3517,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z4881 u60 60) u124 124),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1837,(R (R (R Z5685 u60 60) u100 100) u124 124),Z1837,Z1837⟩,⟨(R u121 Z2544 121),(R Z7362 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z488,Z3713,Z488,Z488⟩,⟨Z1177,(R (R Z5052 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u71 Z2021 71),Z5825,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2690 u60 60),Z7671,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z632,Z3866,Z632,Z632⟩,⟨Z1379,(R Z5276 u63 63),Z1379,Z1379⟩,⟨Z2211,Z6703,Z2211,Z2211⟩,Z2885⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3341,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z884,(R (R Z4666 u60 60) u124 124),Z884,Z884⟩,⟨(R u65 Z1703 65),(R Z5524 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z7004,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z365 71),Z3566,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,Z4927,Z1058,Z1058⟩,⟨Z1900,Z5714,Z1900,Z1900⟩,⟨(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),Z7454,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z535,Z3756,Z535,Z535⟩,⟨Z1220,(R Z5127 u100 100),Z1220,Z1220⟩,⟨Z2058,(R (R Z5858 u60 60) u124 124),Z2058,Z2058⟩,⟨(R Z2741 u54 54),(R Z7770 u98 98),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z675,Z4010,Z675,Z675⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5334,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,Z2923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2936 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z680,Z4058,Z680,Z680⟩,⟨Z1450,(R Z5352 u100 100),Z1450,Z1450⟩,⟨Z2240,Z6784,Z2240,Z2240⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3357,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,(R (R Z4688 u60 60) u124 124),Z926,Z926⟩,⟨Z1720,Z5546,Z1720,Z1720⟩,⟨Z2429,Z7038,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z370 71),Z3591,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1072,Z4943,Z1072,Z1072⟩,⟨Z1909,(R (R Z5730 u60 60) u124 124),Z1909,Z1909⟩,⟨Z2620,Z7460,Z2620,Z2620⟩⟩,⟨⟨(R Z545 u79 79),Z3761,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1230 u96 96),(R Z5134 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2077 u100 100),(R (R (R Z5868 u60 60) u63 63) u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2758,Z7777,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 (R u57 Z2971 57) 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R (R Z4248 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5375,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2275,Z6849,Z2275,Z2275⟩⟩,⟨⟨Z290,Z3428,Z290,Z290⟩,⟨Z968,Z4746,Z968,Z968⟩,⟨Z1791,(R Z5576 u63 63),Z1791,Z1791⟩,⟨Z2463,Z7167,Z2463,Z2463⟩⟩,⟨⟨Z436,Z3642,Z436,Z436⟩,⟨Z1105,(R Z4995 u100 100),Z1105,Z1105⟩,⟨(R Z1949 u54 54),Z5774,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2647,(R Z7551 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u28 Z565 28),Z3801,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1276 121),(R (R Z5188 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6305,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2848,(R Z7809 u98 98),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 Z3182 62),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z802,(R Z4368 u63 63),Z802,Z802⟩,⟨(R u32 Z1556 32),Z5403,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2332,Z6883,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z315 7),Z3471,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),Z4849,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1826,(R Z5669 u100 100),Z1826,Z1826⟩,⟨(R Z2502 u110 110),Z7264,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z477,Z3674,Z477,Z477⟩,⟨(R u7 Z1149 7),(R (R Z5034 u60 60) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5806 u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2666,Z7618,Z2666,Z2666⟩⟩,⟨⟨(R Z597 u92 92),Z3830,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1342 28),Z5227,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6611 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z2866,Z7848,Z2866,Z2866⟩⟩⟩,⟨⟨⟨Z155,(R u128 (R u126 Z3293 126) 128),Z155,Z155⟩,⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5471 u60 60) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u62 Z2365 62),Z6900,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3525,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z4887 u60 60) u124 124),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1871,(R (R (R Z5696 u60 60) u100 100) u124 124),Z1871,Z1871⟩,⟨Z2560,(R Z7372 u98 98),Z2560,Z2560⟩⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨Z1194,Z5063,Z1194,Z1194⟩,⟨Z2038,(R Z5834 u63 63),Z2038,Z2038⟩,⟨Z2705,(R Z7697 u98 98),Z2705,Z2705⟩⟩,⟨⟨(R Z649 u79 79),Z3876,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1387,(R (R Z5301 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2220,(R Z6717 u82 82),Z2220,Z2220⟩,(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2945 57),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4106,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1461,(R Z5358 u100 100),Z1461,Z1461⟩,⟨Z2244,Z6789,Z2244,Z2244⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3375,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,(R (R Z4714 u60 60) u124 124),Z942,Z942⟩,⟨Z1728,(R Z5550 u63 63),Z1728,Z1728⟩,⟨Z2438,Z7071,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z398 1),Z3596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,Z4948,Z1076,Z1076⟩,⟨Z1920,(R Z5737 u63 63),Z1920,Z1920⟩,⟨Z2629,(R Z7465 u98 98),Z2629,Z2629⟩⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,⟨(R Z1234 u96 96),Z5142,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2081 u100 100),Z6009,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7789,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3033 57),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z768 32),Z4286,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u62 Z1507 62),Z5379,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2291 u124 124),(R Z6858 u98 98),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z294,Z3445,Z294,Z294⟩,⟨(R u28 Z972 28),(R Z4783 u63 63),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1813 u100 100),(R (R Z5584 u60 60) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2478 u64 64),Z7193,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z450,Z3649,Z450,Z450⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5002,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5781 u60 60) u124 124),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2652,Z7572,Z2652,Z2652⟩⟩,⟨⟨Z576,Z3808,Z576,Z576⟩,⟨Z1282,(R Z5196 u100 100),Z1282,Z1282⟩,⟨Z2136,Z6343,Z2136,Z2136⟩,⟨Z2852,(R Z7815 u98 98),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3242 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z4420 u63 63),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1594,(R (R Z5410 u60 60) u124 124),Z1594,Z1594⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6887 u82 82),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3495,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z988 28),(R Z4858 u63 63),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1830,(R Z5676 u100 100),Z1830,Z1830⟩,⟨(R u57 Z2518 57),Z7273,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R u71 Z1165 71),(R (R Z5040 u60 60) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5813 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2672,Z7654,Z2672,Z2672⟩⟩,⟨⟨Z605,Z3837,Z605,Z605⟩,⟨(R u28 Z1349 28),(R Z5248 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2194,Z6639,Z2194,Z2194⟩,Z2873⟩⟩,⟨⟨⟨Z165,Z3318,Z165,Z165⟩,⟨Z871,(R (R Z4584 u60 60) u124 124),Z871,Z871⟩,⟨(R u1 Z1663 1),(R (R Z5497 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6939,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z342 7),Z3533,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1046,(R (R Z4899 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1885,(R (R Z5704 u63 63) u100 100),Z1885,Z1885⟩,⟨(R Z2581 u54 54),Z7429,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z514,Z3737,Z514,Z514⟩,⟨(R u32 Z1200 32),(R (R Z5071 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2047,(R Z5842 u63 63),Z2047,Z2047⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z7707 u98 98),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z653,Z3881,Z653,Z653⟩,⟨(R Z1391 u92 92),(R (R (R Z5312 u60 60) u63 63) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2955 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z4182 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1471,Z5363,Z1471,Z1471⟩,⟨Z2251,Z6809,Z2251,Z2251⟩⟩,⟨⟨Z267,Z3386,Z267,Z267⟩,⟨Z948,(R (R Z4724 u60 60) u124 124),Z948,Z948⟩,⟨Z1735,(R Z5565 u63 63),Z1735,Z1735⟩,⟨(R Z2449 u79 79),Z7077,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u65 Z418 65),Z3613,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1081,(R Z4967 u100 100),Z1081,Z1081⟩,⟨Z1924,(R (R Z5750 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2635,(R Z7499 u82 82),Z2635,Z2635⟩⟩,⟨⟨(R u28 Z554 28),Z3782,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1248 57),(R (R Z5155 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6043,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,Z7794,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3056 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z773,(R (R Z4306 u60 60) u124 124),Z773,Z773⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5390,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2295,Z6865,Z2295,Z2295⟩⟩,⟨⟨Z298,Z3451,Z298,Z298⟩,⟨Z976,(R Z4812 u63 63),Z976,Z976⟩,⟨Z1817,(R Z5656 u100 100),Z1817,Z1817⟩,⟨Z2487,Z7232,Z2487,Z2487⟩⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R u7 Z1135 7),Z5014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5786 u60 60) u124 124),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2658,(R Z7597 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z583,Z3822,Z583,Z583⟩,⟨(R u28 Z1299 28),Z5201,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2157,Z6443,Z2157,Z2157⟩,⟨Z2857,Z7825,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3246 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5415 u60 60) u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2347 u125 125),Z6892,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3503,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1003,(R (R Z4874 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1834,(R Z5681 u100 100),Z1834,Z1834⟩,⟨(R u121 Z2538 121),(R Z7299 u98 98),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z485,Z3708,Z485,Z485⟩,⟨(R u71 Z1172 71),(R (R Z5045 u60 60) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R (R Z5821 u60 60) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2682,(R Z7662 u98 98),Z2682,Z2682⟩⟩,⟨⟨Z621,Z3853,Z621,Z621⟩,⟨Z1359,(R (R Z5266 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2206,Z6683,Z2206,Z2206⟩,Z2877⟩⟩,⟨⟨⟨Z184,Z3326,Z184,Z184⟩,⟨Z879,(R (R Z4642 u60 60) u124 124),Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R (R Z5508 u60 60) u63 63) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,Z6990,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z362 71),Z3550,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1053,(R (R Z4919 u60 60) u124 124),Z1053,Z1053⟩,⟨Z1897,Z5709,Z1897,Z1897⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7441,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z519,Z3752,Z519,Z519⟩,⟨Z1209,Z5108,Z1209,Z1209⟩,⟨Z2053,(R (R Z5850 u60 60) u124 124),Z2053,Z2053⟩,⟨Z2735,Z7717,Z2735,Z2735⟩⟩,⟨⟨Z658,Z3978,Z658,Z658⟩,⟨(R u28 Z1396 28),Z5330,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2232,Z6755,Z2232,Z2232⟩,Z2914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2962 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4192,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R (R Z5371 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2260,(R Z6831 u98 98),Z2260,Z2260⟩⟩,⟨⟨Z286,Z3422,Z286,Z286⟩,⟨Z961,Z4737,Z961,Z961⟩,⟨Z1787,Z5572,Z1787,Z1787⟩,⟨(R Z2453 u79 79),Z7113,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z427 65),Z3619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1098 u54 54),Z4975,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1937,Z5764,Z1937,Z1937⟩,⟨Z2643,(R Z7534 u82 82),Z2643,Z2643⟩⟩,⟨⟨(R u28 Z560 28),Z3789,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1268 121),(R (R Z5176 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6111,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2832,(R Z7801 u98 98),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3060 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,(R (R Z4361 u60 60) u124 124),Z780,Z780⟩,⟨(R u62 Z1520 62),Z5397,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2316,Z6874,Z2316,Z2316⟩⟩,⟨⟨(R u7 Z308 7),Z3456,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z980,(R Z4840 u100 100),Z980,Z980⟩,⟨Z1822,(R Z5664 u100 100),Z1822,Z1822⟩,⟨(R u128 Z2497 128),Z7258,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z470,Z3666,Z470,Z470⟩,⟨(R u7 Z1143 7),Z5022,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5794 u60 60) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2662,Z7604,Z2662,Z2662⟩⟩,⟨⟨(R Z593 u92 92),Z3826,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5206 u60 60) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2162,Z6519,Z2162,Z2162⟩,⟨Z2862,Z7832,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3256,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z827 1),(R (R Z4546 u60 60) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u62 Z2358 62),Z6896,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3519,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z4882 u63 63),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1838,(R (R Z5686 u63 63) u100 100),Z1838,Z1838⟩,⟨(R u121 Z2547 121),Z7365,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z489,Z3715,Z489,Z489⟩,⟨Z1182,(R Z5053 u63 63),Z1182,Z1182⟩,⟨(R u71 Z2022 71),(R (R Z5826 u60 60) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2691 u60 60),Z7678,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z635,Z3868,Z635,Z635⟩,⟨Z1381,(R (R Z5283 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2212,Z6705,Z2212,Z2212⟩,Z2888⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3351,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z885,(R (R Z4668 u60 60) u124 124),Z885,Z885⟩,⟨(R u65 Z1704 65),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u63 63),Z7005,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z3568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,(R (R Z4935 u60 60) u124 124),Z1060,Z1060⟩,⟨Z1902,(R (R Z5715 u60 60) u124 124),Z1902,Z1902⟩,⟨(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),Z7456,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R Z540 u79 79),Z3757,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1221,(R Z5128 u100 100),Z1221,Z1221⟩,⟨Z2059,(R (R Z5860 u60 60) u124 124),Z2059,Z2059⟩,⟨(R Z2743 u54 54),(R Z7771 u98 98),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z676,(R (R Z4041 u60 60) u124 124),Z676,Z676⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5336,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2236,Z6760,Z2236,Z2236⟩,(R u128 Z2924 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2938 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z683,Z4082,Z683,Z683⟩,⟨Z1455,(R Z5353 u100 100),Z1455,Z1455⟩,⟨Z2241,(R Z6785 u98 98),Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3359,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R (R Z4702 u60 60) u124 124),Z938,Z938⟩,⟨Z1723,Z5547,Z1723,Z1723⟩,⟨Z2430,(R Z7060 u98 98),Z2430,Z2430⟩⟩,⟨⟨Z386,Z3593,Z386,Z386⟩,⟨Z1073,Z4944,Z1073,Z1073⟩,⟨Z1911,(R Z5731 u63 63),Z1911,Z1911⟩,⟨Z2621,(R Z7461 u98 98),Z2621,Z2621⟩⟩,⟨⟨Z546,Z3762,Z546,Z546⟩,⟨Z1231,(R Z5135 u100 100),Z1231,Z1231⟩,⟨(R Z2078 u100 100),(R (R Z5869 u60 60) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2761,Z7778,Z2761,Z2761⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 (R u57 Z2972 57) 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4260,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5376,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2281,Z6851,Z2281,Z2281⟩⟩,⟨⟨Z291,Z3430,Z291,Z291⟩,⟨Z969,(R (R Z4749 u60 60) u124 124),Z969,Z969⟩,⟨Z1803,(R (R Z5579 u60 60) u124 124),Z1803,Z1803⟩,⟨Z2472,Z7168,Z2472,Z2472⟩⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4996 u100 100),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1950 u54 54),Z5776,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2648,(R Z7552 u82 82),Z2648,Z2648⟩⟩,⟨⟨(R u28 Z566 28),Z3803,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1277 121),(R (R Z5190 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6307,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2849 u63 63),(R Z7810 u98 98),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z3183 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z4408,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1579 u63 63),Z5404,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,Z6884,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z316 7),Z3472,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z985 28),Z4852,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1827,(R (R (R Z5670 u60 60) u100 100) u124 124),Z1827,Z1827⟩,⟨Z2507,(R Z7265 u98 98),Z2507,Z2507⟩⟩,⟨⟨Z478,Z3675,Z478,Z478⟩,⟨(R u71 Z1158 71),Z5036,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z5808,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2667,Z7624,Z2667,Z2667⟩⟩,⟨⟨(R Z598 u92 92),Z3831,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1346 28),Z5230,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6615 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z2868⟩⟩,⟨⟨⟨Z162,(R u128 (R u126 Z3304 126) 128),Z162,Z162⟩,⟨(R u65 Z856 65),Z4574,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5479 u60 60) u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u62 Z2367 62),(R Z6924 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z339 7),Z3527,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,(R Z4888 u63 63),Z1023,Z1023⟩,⟨Z1873,(R Z5699 u100 100),Z1873,Z1873⟩,⟨Z2563,(R Z7375 u98 98),Z2563,Z2563⟩⟩,⟨⟨Z499,Z3729,Z499,Z499⟩,⟨Z1195,Z5064,Z1195,Z1195⟩,⟨Z2041,(R (R Z5835 u60 60) u124 124),Z2041,Z2041⟩,⟨(R (R Z2713 u100 100) u124 124),Z7701,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z650,Z3877,Z650,Z650⟩,⟨(R Z1388 u92 92),(R (R Z5305 u60 60) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2221,Z6719,Z2221,Z2221⟩,(R Z2903 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z2946 57),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4114 u60 60) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1464,(R Z5359 u100 100),Z1464,Z1464⟩,⟨Z2246,Z6791,Z2246,Z2246⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3382,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R (R Z4716 u60 60) u124 124),Z943,Z943⟩,⟨Z1729,(R (R Z5557 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2439,Z7073,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z402 1),Z3609,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1077,(R (R Z4950 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1921,(R (R Z5741 u60 60) u124 124),Z1921,Z1921⟩,⟨Z2632,Z7469,Z2632,Z2632⟩⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,⟨Z1235,(R (R Z5146 u60 60) u124 124),Z1235,Z1235⟩,⟨(R Z2082 u100 100),Z6029,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7791,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3034 57),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z769,Z4290,Z769,Z769⟩,⟨(R u62 Z1509 62),(R (R Z5380 u60 60) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6859 u98 98),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨Z295,Z3446,Z295,Z295⟩,⟨Z973,Z4792,Z973,Z973⟩,⟨(R Z1814 u100 100),(R (R (R Z5586 u60 60) u63 63) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2480 u64 64),Z7198,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z452,Z3651,Z452,Z452⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5005,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5782 u63 63),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2655,Z7573,Z2655,Z2655⟩⟩,⟨⟨Z577,Z3809,Z577,Z577⟩,⟨Z1288,Z5197,Z1288,Z1288⟩,⟨Z2145,Z6345,Z2145,Z2145⟩,⟨Z2853,(R Z7817 u98 98),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3243 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z4478 u100 100),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1597,Z5412,Z1597,Z1597⟩,⟨(R (R Z2344 u110 110) u125 125),Z6888,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3498,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z989,Z4860,Z989,Z989⟩,⟨Z1831,(R (R (R Z5678 u60 60) u100 100) u124 124),Z1831,Z1831⟩,⟨(R u57 Z2521 57),Z7288,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z482,Z3691,Z482,Z482⟩,⟨(R u71 Z1167 71),(R Z5041 u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R (R Z5814 u60 60) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2673,Z7656,Z2673,Z2673⟩⟩,⟨⟨Z609,Z3839,Z609,Z609⟩,⟨Z1352,(R Z5250 u100 100),Z1352,Z1352⟩,⟨Z2196,Z6641,Z2196,Z2196⟩,Z2874⟩⟩,⟨⟨⟨Z166,Z3319,Z166,Z166⟩,⟨Z873,(R (R Z4614 u60 60) u124 124),Z873,Z873⟩,⟨(R u1 Z1666 1),(R (R Z5501 u60 60) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,Z6941,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z343 7),Z3534,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1049,(R Z4900 u63 63),Z1049,Z1049⟩,⟨Z1893,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1893,Z1893⟩,⟨(R Z2582 u54 54),Z7430,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z515,Z3738,Z515,Z515⟩,⟨Z1201,(R (R Z5086 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2049,(R (R Z5845 u60 60) u124 124),Z2049,Z2049⟩,⟨(R (R Z2718 u100 100) u124 124),(R Z7710 u98 98),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z654,(R Z3927 u100 100),Z654,Z654⟩,⟨(R Z1392 u92 92),(R Z5315 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2226,Z6733,Z2226,Z2226⟩,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2956 121),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R (R Z4183 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1472,Z5365,Z1472,Z1472⟩,⟨Z2253,Z6818,Z2253,Z2253⟩⟩,⟨⟨Z268,Z3388,Z268,Z268⟩,⟨Z950,(R (R (R Z4730 u60 60) u63 63) u124 124),Z950,Z950⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R Z2450 u79 79),Z7078,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z421 65),Z3614,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨Z1925,(R (R (R Z5752 u60 60) u63 63) u124 124),Z1925,Z1925⟩,⟨Z2637,(R Z7510 u82 82),Z2637,Z2637⟩⟩,⟨⟨Z555,Z3783,Z555,Z555⟩,⟨(R u57 Z1250 57),(R (R Z5163 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z6047 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2826,Z7796,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3057 121),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z774 32),(R (R Z4307 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5391,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2304,Z6867,Z2304,Z2304⟩⟩,⟨⟨(R u7 Z304 7),Z3452,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z977,(R (R Z4824 u60 60) u124 124),Z977,Z977⟩,⟨Z1819,(R Z5657 u100 100),Z1819,Z1819⟩,⟨(R u128 Z2488 128),Z7233,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,⟨(R u7 Z1137 7),Z5015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5787 u63 63),Z1977,Z1977⟩,⟨Z2659,Z7598,Z2659,Z2659⟩⟩,⟨⟨Z585,Z3823,Z585,Z585⟩,⟨(R u28 Z1302 28),Z5202,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2159,Z6497,Z2159,Z2159⟩,⟨Z2858,Z7827,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z819 1),(R (R (R Z4508 u60 60) u100 100) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5417 u60 60) u63 63) u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u62 Z2351 62),(R Z6893 u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3505,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1006,(R Z4875 u63 63),Z1006,Z1006⟩,⟨Z1835,(R Z5682 u100 100),Z1835,Z1835⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨(R u71 Z1174 71),(R Z5046 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z5822 u63 63),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2685,(R Z7665 u98 98),Z2685,Z2685⟩⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2207,Z6695,Z2207,Z2207⟩,Z2878⟩⟩,⟨⟨⟨Z188,Z3328,Z188,Z188⟩,⟨Z881,(R (R Z4644 u60 60) u124 124),Z881,Z881⟩,⟨(R u65 Z1700 65),(R Z5521 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,(R Z7001 u98 98),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z363 71),Z3551,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1054,Z4921,Z1054,Z1054⟩,⟨Z1898,Z5710,Z1898,Z1898⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7442,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z522,Z3754,Z522,Z522⟩,⟨Z1212,Z5111,Z1212,Z1212⟩,⟨Z2054,(R (R (R Z5852 u60 60) u63 63) u124 124),Z2054,Z2054⟩,⟨Z2738,Z7725,Z2738,Z2738⟩⟩,⟨⟨Z663,Z3986,Z663,Z663⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5332,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2233,(R Z6756 u98 98),Z2233,Z2233⟩,(R u128 Z2921 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2963 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4200,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,(R Z5372 u63 63),Z1490,Z1490⟩,⟨Z2264,Z6832,Z2264,Z2264⟩⟩,⟨⟨Z287,Z3424,Z287,Z287⟩,⟨Z964,Z4741,Z964,Z964⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨Z2454,Z7158,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z428 65),Z3620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1100 u54 54),(R (R Z4977 u60 60) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1942,(R (R Z5766 u60 60) u124 124),Z1942,Z1942⟩,⟨Z2644,(R Z7537 u82 82),Z2644,Z2644⟩⟩,⟨⟨(R u28 Z562 28),Z3795,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1270 121),(R (R Z5181 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6151,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2838,(R Z7803 u98 98),Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 (R u57 Z3129 57) 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z795,(R (R Z4362 u60 60) u124 124),Z795,Z795⟩,⟨Z1553,Z5399,Z1553,Z1553⟩,⟨Z2318,Z6875,Z2318,Z2318⟩⟩,⟨⟨(R u7 Z309 7),Z3458,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z981 28),(R Z4842 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1823,(R Z5665 u100 100),Z1823,Z1823⟩,⟨Z2498,Z7260,Z2498,Z2498⟩⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R u7 Z1145 7),(R (R Z5027 u60 60) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5795 u63 63),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2663,(R Z7607 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z594,Z3827,Z594,Z594⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5207 u63 63),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2166,Z6527,Z2166,Z2166⟩,⟨Z2863,Z7834,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z4548 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5454,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u62 Z2360 62),Z6897,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z334,Z3521,Z334,Z334⟩,⟨(R Z1019 u82 82),Z4883,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1839,(R Z5688 u100 100),Z1839,Z1839⟩,⟨(R u121 Z2548 121),Z7366,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z490,Z3716,Z490,Z490⟩,⟨Z1189,(R (R Z5054 u60 60) u124 124),Z1189,Z1189⟩,⟨(R u71 Z2023 71),(R (R Z5830 u60 60) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2693,Z7679,Z2693,Z2693⟩⟩,⟨⟨Z644,Z3873,Z644,Z644⟩,⟨Z1384,(R Z5284 u63 63),Z1384,Z1384⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,Z2897⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3352,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z887,Z4674,Z887,Z887⟩,⟨(R Z1706 u98 98),(R (R Z5540 u60 60) u124 124),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2426 u63 63),Z7007,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),Z3570,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1064,Z4938,Z1064,Z1064⟩,⟨Z1903,(R Z5716 u63 63),Z1903,Z1903⟩,⟨Z2613,Z7457,Z2613,Z2613⟩⟩,⟨⟨(R Z541 u79 79),Z3758,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1224,(R Z5131 u100 100),Z1224,Z1224⟩,⟨Z2071,(R (R (R Z5862 u60 60) u63 63) u124 124),Z2071,Z2071⟩,⟨(R Z2744 u54 54),(R Z7772 u98 98),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z677,(R (R Z4042 u60 60) u124 124),Z677,Z677⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5337,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2237,Z6764,Z2237,Z2237⟩,(R Z2927 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2942 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z689,Z4094,Z689,Z689⟩,⟨Z1458,(R Z5354 u100 100),Z1458,Z1458⟩,⟨Z2242,Z6786,Z2242,Z2242⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3372,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R (R Z4703 u60 60) u124 124),Z940,Z940⟩,⟨Z1724,Z5548,Z1724,Z1724⟩,⟨Z2432,Z7061,Z2432,Z2432⟩⟩,⟨⟨Z387,Z3594,Z387,Z387⟩,⟨Z1074,Z4945,Z1074,Z1074⟩,⟨Z1914,Z5732,Z1914,Z1914⟩,⟨Z2623,(R Z7463 u98 98),Z2623,Z2623⟩⟩,⟨⟨Z547,Z3763,Z547,Z547⟩,⟨(R Z1232 u96 96),(R (R (R Z5136 u60 60) u100 100) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2079 u100 100),(R (R (R Z5871 u60 60) u63 63) u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2764,Z7785,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R Z4266 u100 100),Z758,Z758⟩,⟨(R Z1499 u125 125),Z5377,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6852,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨Z292,Z3441,Z292,Z292⟩,⟨Z970,(R (R Z4766 u60 60) u124 124),Z970,Z970⟩,⟨Z1805,(R (R Z5582 u60 60) u124 124),Z1805,Z1805⟩,⟨(R Z2475 u64 64),Z7173,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z444,Z3645,Z444,Z444⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z4997 u100 100),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z1954,(R (R Z5777 u60 60) u124 124),Z1954,Z1954⟩,⟨Z2649,(R Z7558 u82 82),Z2649,Z2649⟩⟩,⟨⟨Z573,Z3805,Z573,Z573⟩,⟨(R u121 Z1279 121),(R (R (R Z5192 u60 60) u63 63) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6331,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2850 u63 63),(R Z7812 u98 98),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z3193 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z806 u79 79),(R (R Z4414 u60 60) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1590,(R (R Z5406 u60 60) u124 124),Z1590,Z1590⟩,⟨Z2336,Z6885,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z317 7),Z3488,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z986,Z4856,Z986,Z986⟩,⟨Z1828,(R Z5673 u100 100),Z1828,Z1828⟩,⟨(R u57 Z2509 57),(R Z7267 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z479,Z3677,Z479,Z479⟩,⟨(R u71 Z1161 71),Z5037,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z5809 u60 60) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2669,Z7641,Z2669,Z2669⟩⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,⟨(R u28 Z1347 28),(R (R Z5233 u60 60) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6623 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z2869⟩⟩,⟨⟨⟨Z163,(R u128 (R (R Z3315 u96 96) u124 124) 128),Z163,Z163⟩,⟨(R Z859 u82 82),Z4578,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5486 u60 60) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u62 Z2368 62),Z6925,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 Z340 7),Z3530,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,(R (R Z4892 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1874,(R (R (R Z5700 u60 60) u100 100) u124 124),Z1874,Z1874⟩,⟨Z2570,Z7412,Z2570,Z2570⟩⟩,⟨⟨Z500,Z3733,Z500,Z500⟩,⟨(R u32 Z1197 32),Z5066,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2042,(R (R (R Z5837 u60 60) u63 63) u124 124),Z2042,Z2042⟩,⟨(R Z2714 u124 124),Z7702,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z651 u79 79),Z3878,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1389 u92 92),(R (R Z5308 u60 60) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2222,Z6720,Z2222,Z2222⟩,(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2947 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4116 u60 60) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1469,(R (R (R Z5361 u60 60) u100 100) u124 124),Z1469,Z1469⟩,⟨Z2247,(R Z6794 u82 82),Z2247,Z2247⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3384,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z945,(R Z4718 u63 63),Z945,Z945⟩,⟨Z1730,Z5562,Z1730,Z1730⟩,⟨Z2441,(R Z7074 u98 98),Z2441,Z2441⟩⟩,⟨⟨Z410,Z3610,Z410,Z410⟩,⟨Z1078,(R Z4951 u63 63),Z1078,Z1078⟩,⟨Z1922,(R (R Z5745 u60 60) u124 124),Z1922,Z1922⟩,⟨Z2633,Z7484,Z2633,Z2633⟩⟩,⟨⟨(R u28 Z552 28),Z3778,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1239 57),Z5150,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R (R Z2770 u118 118) u125 125),Z7792,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3043 u60 60) u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z770 32),Z4298,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u62 Z1510 62),(R Z5381 u63 63),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6861 u98 98),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨Z296,Z3447,Z296,Z296⟩,⟨Z974,(R (R Z4797 u60 60) u124 124),Z974,Z974⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2485,Z7223,Z2485,Z2485⟩⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨Z1129,(R (R Z5010 u60 60) u124 124),Z1129,Z1129⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5784 u60 60) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2656,Z7576,Z2656,Z2656⟩⟩,⟨⟨Z579,Z3818,Z579,Z579⟩,⟨(R u28 Z1290 28),Z5198,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2151,(R Z6395 u82 82),Z2151,Z2151⟩,⟨Z2854,Z7821,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R u128 Z3244 128),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z811,(R Z4494 u100 100),Z811,Z811⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5413 u60 60) u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6889,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3500,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z990 28),(R (R Z4866 u60 60) u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1832,(R (R Z5679 u63 63) u100 100),Z1832,Z1832⟩,⟨(R u57 Z2522 57),Z7295,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z483,Z3696,Z483,Z483⟩,⟨(R u71 Z1169 71),Z5042,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R (R (R Z5816 u60 60) u63 63) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2678,Z7658,Z2678,Z2678⟩⟩,⟨⟨Z615,Z3840,Z615,Z615⟩,⟨Z1353,(R Z5253 u100 100),Z1353,Z1353⟩,⟨Z2198,Z6673,Z2198,Z2198⟩,Z2875⟩⟩,⟨⟨⟨Z179,Z3321,Z179,Z179⟩,⟨Z875,(R (R Z4616 u60 60) u124 124),Z875,Z875⟩,⟨(R u1 Z1672 1),(R (R Z5504 u60 60) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2405,(R Z6957 u82 82),Z2405,Z2405⟩⟩,⟨⟨(R u7 Z344 7),Z3545,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1050,(R (R Z4901 u60 60) u124 124),Z1050,Z1050⟩,⟨Z1894,(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),Z1894,Z1894⟩,⟨(R Z2585 u54 54),Z7435,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z517,Z3739,Z517,Z517⟩,⟨(R u32 Z1202 32),(R Z5090 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2050,(R (R Z5848 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2719,Z7713,Z2719,Z2719⟩⟩,⟨⟨Z655,(R (R Z3966 u60 60) u124 124),Z655,Z655⟩,⟨Z1393,(R (R Z5325 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2228,Z6744,Z2228,Z2228⟩,(R u128 Z2912 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2957 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R (R Z4184 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,Z5366,Z1484,Z1484⟩,⟨Z2255,Z6824,Z2255,Z2255⟩⟩,⟨⟨Z269,Z3390,Z269,Z269⟩,⟨Z952,(R (R (R Z4732 u60 60) u63 63) u124 124),Z952,Z952⟩,⟨Z1773,(R (R Z5570 u60 60) u124 124),Z1773,Z1773⟩,⟨(R Z2451 u79 79),Z7079,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u65 Z422 65),Z3615,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1087,Z4972,Z1087,Z1087⟩,⟨Z1928,(R (R Z5759 u60 60) u124 124),Z1928,Z1928⟩,⟨Z2640,(R Z7520 u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u28 Z556 28),Z3784,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u57 Z1251 57),(R (R Z5170 u60 60) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2099 57),Z6057,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2829,(R Z7798 u98 98),Z2829,Z2829⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3058 121),Z35,Z35⟩,⟨(R u32 Z777 32),(R (R Z4308 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u62 Z1518 62),Z5393,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2310,Z6869,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z305 7),Z3454,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z978 28),(R Z4825 u63 63),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1820,(R Z5660 u100 100),Z1820,Z1820⟩,⟨Z2489,Z7239,Z2489,Z2489⟩⟩,⟨⟨Z467,Z3663,Z467,Z467⟩,⟨(R u7 Z1139 7),Z5017,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5788 u60 60) u63 63) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2660,Z7601,Z2660,Z2660⟩⟩,⟨⟨Z587,Z3824,Z587,Z587⟩,⟨Z1313,Z5204,Z1313,Z1313⟩,⟨Z2160,Z6513,Z2160,Z2160⟩,⟨Z2859,Z7828,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3254,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z4510 u63 63) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1605 u79 79),Z5424,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u62 Z2354 62),Z6894,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3506,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1015,Z4878,Z1015,Z1015⟩,⟨Z1836,(R Z5684 u100 100),Z1836,Z1836⟩,⟨(R u121 Z2542 121),Z7348,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,⟨(R u71 Z1175 71),(R (R Z5049 u60 60) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2689,Z7668,Z2689,Z2689⟩⟩,⟨⟨Z631,Z3861,Z631,Z631⟩,⟨Z1378,(R (R Z5275 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2210,Z6699,Z2210,Z2210⟩,Z2884⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3335,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z882,Z4658,Z882,Z882⟩,⟨(R u65 Z1701 65),(R Z5522 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2414,Z7003,Z2414,Z2414⟩⟩,⟨⟨(R u71 Z364 71),Z3563,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1056,Z4923,Z1056,Z1056⟩,⟨Z1899,Z5711,Z1899,Z1899⟩,⟨(R (R (R Z2610 u82 82) u98 98) u122 122),(R Z7453 u98 98),(R (R (R Z2610 u82 82) u98 98) u122 122),(R (R (R Z2610 u82 82) u98 98) u122 122)⟩⟩,⟨⟨Z529,Z3755,Z529,Z529⟩,⟨Z1215,(R (R Z5113 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2055,(R (R Z5855 u60 60) u124 124),Z2055,Z2055⟩,⟨(R Z2740 u54 54),(R Z7769 u98 98),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z664,(R Z4002 u100 100),Z664,Z664⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5333,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2234,Z6757,Z2234,Z2234⟩,(R u128 Z2922 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4220,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5373,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2269,Z6834,Z2269,Z2269⟩⟩,⟨⟨Z288,Z3425,Z288,Z288⟩,⟨Z966,Z4743,Z966,Z966⟩,⟨Z1789,Z5574,Z1789,Z1789⟩,⟨Z2459,Z7163,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z430 65),Z3633,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1101 u54 54),(R Z4991 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z1945 u54 54),(R (R Z5772 u60 60) u124 124),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2645,(R (R Z7541 u82 82) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u28 Z563 28),Z3799,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1271 121),Z5184,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6159,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2846 u63 63),(R Z7806 u98 98),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u57 Z3130 57) 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,(R (R Z4363 u60 60) u124 124),Z797,Z797⟩,⟨(R u32 Z1554 32),(R (R Z5401 u60 60) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2319,Z6876,Z2319,Z2319⟩⟩,⟨⟨(R u7 Z312 7),Z3469,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z982,(R Z4846 u100 100),Z982,Z982⟩,⟨Z1824,(R Z5666 u100 100),Z1824,Z1824⟩,⟨(R u128 Z2499 128),Z7261,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z473,Z3671,Z473,Z473⟩,⟨(R u7 Z1146 7),Z5029,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5800 u60 60) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2664,(R Z7610 u98 98),Z2664,Z2664⟩⟩,⟨⟨(R Z595 u92 92),Z3828,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5220 u60 60) u124 124),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6585,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z2864,Z7844,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),Z4562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),(R (R Z5462 u60 60) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u62 Z2362 62),Z6898,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3522,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4884,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1843,(R Z5689 u100 100),Z1843,Z1843⟩,⟨(R u121 Z2550 121),Z7368,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z491,Z3718,Z491,Z491⟩,⟨(R u32 Z1191 32),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2030,(R Z5831 u63 63),Z2030,Z2030⟩,⟨Z2696,Z7681,Z2696,Z2696⟩⟩,⟨⟨(R Z646 u79 79),Z3874,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1385,(R (R Z5290 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2217,Z6715,Z2217,Z2217⟩,(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨⟨Z194,Z3353,Z194,Z194⟩,⟨Z917,(R (R Z4685 u60 60) u124 124),Z917,Z917⟩,⟨Z1715,Z5544,Z1715,Z1715⟩,⟨(R Z2427 u63 63),(R Z7014 u98 98),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),Z3585,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1067,(R Z4940 u100 100),Z1067,Z1067⟩,⟨Z1905,(R (R Z5723 u60 60) u124 124),Z1905,Z1905⟩,⟨Z2616,Z7458,Z2616,Z2616⟩⟩,⟨⟨Z543,Z3759,Z543,Z543⟩,⟨Z1227,(R Z5132 u100 100),Z1227,Z1227⟩,⟨Z2072,(R (R Z5864 u60 60) u124 124),Z2072,Z2072⟩,⟨Z2745,(R Z7774 u98 98),Z2745,Z2745⟩⟩,⟨⟨Z678,(R (R Z4044 u60 60) u124 124),Z678,Z678⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R Z5338 u60 60) u124 124),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2238,(R Z6779 u82 82),Z2238,Z2238⟩,(R u57 Z2933 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47066 ok47066)
