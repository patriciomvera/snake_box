import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28613 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412526029114077249560) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 118755510911012) (lf 127004935774371) (lf 127004935774371)) (lf 981897982156300482) (lf 16175161575)) (node (node (lf 1302673) (lf 7895981175048344272936) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 7010456379322219577356) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14698586323) (lf 17114783975)) (node (node (lf 47830836387863) (lf 125356405981236) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148162708) (lf 6493974574551758274586) (lf 12148162708) (lf 12148162708)) (lf 122610245066955) (lf 3244321)) (node (node (lf 720662262378037388) (lf 1884262) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516129) (lf 7969786166841337839658) (lf 516129) (lf 516129)) (lf 15504023779) (lf 3539291))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 630578717038575624) (lf 3288670247) (lf 3288670247)) (lf 112713566560397) (lf 1144046262452797614)) (node (node (lf 5436219409) (lf 123156577386536) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8560172032700990390284) (lf 12819243183) (lf 12819243183)) (lf 117112149942421) (lf 1720444884831944766)) (node (node (lf 5972893719) (lf 123157516910646) (lf 5972893719) (lf 5972893719)) (node (lf 450613) (lf 7969903251635556663322) (lf 450613) (lf 450613)) (lf 105785658228184424664121374) (lf 3309873)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 7969876249829001691198) (lf 15235375299) (lf 15235375299)) (lf 13134604255219358924836) (lf 3424615))) (node (node (node (lf 1188972292932182020) (lf 139648178307096) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 97318121824393) (lf 792708304429416456) (lf 97318121824393) (lf 97318121824393)) (lf 14966989007) (lf 974965)) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 7674755343157132083220) (lf 132503030849709) (lf 132503030849709)) (lf 135804653084887) (lf 3227913)) (node (node (lf 1269787) (lf 9371927876426256826426) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 7969849211738563002400) (lf 12550758555) (lf 12550758555)) (lf 140202699579599) (lf 3408193)) (node (node (lf 725166411895472272) (lf 126458467762266) (lf 725166411895472272) (lf 725166411895472272)) (lf 1026932878448541828) (lf 15504007335) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 6272559594774731063308) (lf 129204227498147) (lf 129204227498147)) (lf 132506252353741) (lf 2023635)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 122052099211286) (lf 3959873587) (lf 3959873587)) (lf 123709622509781) (lf 3227927)) (node (node (lf 981886983952629915) (lf 1736788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341879) (lf 936845484885409828) (lf 8523341879) (lf 8523341879)) (lf 1585320401054597152) (lf 3178833)) (node (node (lf 55528894275589) (lf 139654083887216) (lf 55528894275589) (lf 55528894275589)) (lf 126458200178887) (lf 132506789404841) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 972870986255499306) (lf 100617059360931) (lf 100617059360931)) (lf 1053962173398212802) (lf 17114734823)) (node (node (lf 1695903) (lf 100066832859176) (lf 1695903) (lf 1695903)) (node (lf 11611234445) (lf 7010483400919983849484) (lf 11611234445) (lf 11611234445)) (lf 14430134467) (lf 16577781943)) (node (node (lf 10256777044238889312274) (lf 9371999930721760002100) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4228309015) (lf 972862187813240858) (lf 4228309015) (lf 4228309015)) (lf 122060489244874) (lf 3227943)) (node (node (lf 6375612447) (lf 1966192) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7674728333653995716650) (lf 1597507) (lf 1597507)) (lf 15772475619) (lf 3342687))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 693629111150755848) (lf 7046766631) (lf 7046766631)) (lf 114362968260748) (lf 1144042963649282222)) (node (node (lf 14026940557) (lf 131952670539816) (lf 14026940557) (lf 14026940557)) (node (lf 1433771) (lf 7010456383720266088468) (lf 1433771) (lf 1433771)) (lf 972894631594852500) (lf 3162371)) (node (node (lf 5972959257) (lf 131953610063926) (lf 5972959257) (lf 5972959257)) (node (lf 434201) (lf 8191327230915257237530) (lf 434201) (lf 434201)) (lf 140202833862875) (lf 3277113)) (node (node (lf 53328528777241) (lf 128657088397396) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 8191291221909447508030) (lf 55531042086981) (lf 55531042086981)) (lf 15369781444) (lf 3441003))) (node (node (node (lf 92919001391241) (lf 8412490002516081475612) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768366002312) (lf 8560036922513145774088) (lf 96768366002312) (lf 96768366002312)) (lf 1695947) (lf 1007735)) (node (node (lf 14161240211) (lf 128654404042796) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8191327227616722354196) (lf 132503030833297) (lf 132503030833297)) (lf 9076798002144061571270) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 128655343566906) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855786745484361882) (lf 7969885240535582031904) (lf 855786745484361882) (lf 855786745484361882)) (lf 9371954918371161194654) (lf 3195205)) (node (node (lf 1008894837687255184) (lf 125359358771296) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630279) (lf 15503777959) (lf 3375485))) (node (node (node (lf 774704907479523460) (lf 8412670146501176623132) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167055019) (lf 7305577262904345001996) (lf 129205167055019) (lf 129205167055019)) (lf 1080987069898670284) (lf 1728691)) (node (node (lf 99516071190661) (lf 112162266251316) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 972870983906312214) (lf 12550856883) (lf 12550856883)) (lf 123159866687700) (lf 3195163)) (node (node (lf 18143888236565) (lf 139652339056726) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 1044939574134423588) (lf 105015911309471) (lf 105015911309471)) (lf 123709622460577) (lf 3375445)) (node (node (lf 1368103) (lf 720652914447876108) (lf 1368103) (lf 1368103)) (lf 58829979623499) (lf 128108541542568) (lf 8412417942723020161048)))) (node (node (node (node (lf 1335429) (lf 9371783742546483036184) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487970) (lf 999903578733396030) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 42336231399437) (lf 17114685671)) (node (node (lf 1140957193) (lf 112161460944936) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1044912086343516172) (lf 3288719403) (lf 3288719403)) (lf 8043744303020015894674) (lf 1007723)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 6494019610548032061466) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3162411)) (node (node (lf 4228112407) (lf 119860458373196) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 7969849220534656024624) (lf 13356277955) (lf 13356277955)) (lf 15772442787) (lf 3514795))) (node (node (node (lf 10000375941) (lf 9371927857734559154200) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 5903651732698609958920) (lf 57727649128485) (lf 57727649128485)) (lf 5436465227) (lf 202317723664432)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7969714097152671875092) (lf 1450033) (lf 1450033)) (lf 48934106587207) (lf 3252619)) (node (node (lf 119307280490633) (lf 126456320278586) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 1044923081459793952) (lf 34638576050203) (lf 34638576050203)) (lf 123710025162911) (lf 3440955)) (node (node (lf 87046200935750735069642768) (lf 123159664394326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 8560226106682844512324) (lf 125907840311491) (lf 125907840311491)) (lf 13208400238713586335782) (lf 3408241))) (node (node (node (lf 92369178402948) (lf 98966515908636) (lf 92369178402948) (lf 92369178402948)) (node (lf 1044931881915957384) (lf 8191147077034557440008) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1712209) (lf 1007715)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 972862187813158934) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1108007568621101254) (lf 3162383)) (node (node (lf 120407060603027) (lf 123158993305676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482925) (lf 792724797103849508) (lf 1482925) (lf 1482925)) (lf 1843297) (lf 3260743)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 1468229559387742274) (lf 62129454243941) (lf 3473789))) (node (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 8191020978444014092300) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1080987069898653840) (lf 958517)) (node (node (lf 117110136283269) (lf 9371900851529957670964) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 972881979022753814) (lf 12550824083) (lf 12550824083)) (lf 123159866687640) (lf 3375389)) (node (node (lf 1279039888305635348) (lf 1785946) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551833759) (lf 999917870841004068) (lf 140200551833759) (lf 140200551833759)) (lf 1013431976446263456) (lf 3539285)) (node (node (lf 56628540203047) (lf 111058526748694) (lf 56628540203047) (lf 56628540203047)) (lf 120410416455883) (lf 1630370142498865226) (lf 8264898033328603856920)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 972891876976427088) (lf 26940786663461) (lf 26940786663461)) (lf 1495237412451287052) (lf 17114685615)) (node (node (lf 3288473609) (lf 116559507521576) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 7969786150348663422988) (lf 4228243499) (lf 4228243499)) (lf 12544308436063486623764) (lf 2089087)) (node (node (lf 2214797335) (lf 112162400469046) (lf 2214797335) (lf 2214797335)) (node (lf 135252682399922) (lf 7969849208440028119066) (lf 135252682399922) (lf 135252682399922)) (lf 69825498701911) (lf 3375405)) (node (node (lf 12819112095) (lf 128656551526476) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8191264192615101841456) (lf 13624729795) (lf 13624729795)) (lf 57731139018789) (lf 3457381))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 6493974564656153624584) (lf 3288670217) (lf 3288670217)) (lf 6375989323) (lf 16175145137)) (node (node (lf 1204243) (lf 1409068) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 7969786154746709934100) (lf 7583703085) (lf 7583703085)) (lf 52232641372183) (lf 3482023)) (node (node (lf 118757994471572) (lf 116560715481146) (lf 118757994471572) (lf 118757994471572)) (node (lf 11585104749883086422042) (lf 7969786161343779700768) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 140202699612375) (lf 3244351)) (node (node (lf 88521223381137) (lf 131955757547606) (lf 88521223381137) (lf 88521223381137)) (lf 125907840311429) (lf 15638257863) (lf 3359091))) (node (node (node (lf 9887652997286160605188) (lf 102265050841116) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 10994520702001000833058) (lf 5682263784414951669772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12396716473473078771728) (lf 811059)) (node (node (lf 46732801122309) (lf 9371783757939645825076) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 93461307228182) (lf 3691421747) (lf 3691421747)) (lf 48934106603545) (lf 3293455)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 972870983906312228) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3195211)) (node (node (lf 15235113123) (lf 128658296356966) (lf 15235113123) (lf 15235113123)) (lf 127008023044291) (lf 13282160193960349040680) (lf 3383707))) (node (node (node (lf 385055) (lf 9371999917527620468764) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 765688905285681164) (lf 26941055131685) (lf 26941055131685)) (lf 6107619411) (lf 8523800631)) (node (node (lf 7822230218758660702340) (lf 119858847760436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187605) (lf 972888576092618774) (lf 3557187605) (lf 3557187605)) (lf 12765696389844703002698) (lf 3490077)) (node (node (lf 88521223397525) (lf 128658162139236) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019321196232862) (lf 8560081975002093977638) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7181475939) (lf 3391835)) (node (node (lf 10847144912193109426215) (lf 972862190162477082) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 129207314784459) (lf 15772442795) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 127551604064292) (lf 100617059377319) (lf 100617059377319)) (lf 1053955576194228418) (lf 17114734827)) (node (node (lf 1433745) (lf 8264916056523206393896) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 7969687071156861091852) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14295916739) (lf 17114783959)) (node (node (lf 47832447000599) (lf 9371972909123995729972) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7010483408616565243930) (lf 1499191) (lf 1499191)) (lf 122610245066907) (lf 3195173)) (node (node (lf 1302559) (lf 131957099724906) (lf 1302559) (lf 1302559)) (node (lf 4228259873) (lf 8560081977201117233194) (lf 4228259873) (lf 4228259873)) (lf 15772459235) (lf 3162463))) (node (node (node (lf 4630585349) (lf 9371900836136794882072) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 6272523563778688778248) (lf 26940786663433) (lf 26940786663433)) (lf 114912724033677) (lf 1080992568866095278)) (node (node (lf 9731940489) (lf 125355600674856) (lf 9731940489) (lf 9731940489)) (node (lf 1450159) (lf 8191327223218675843084) (lf 1450159) (lf 1450159)) (lf 119311307415701) (lf 17114783967)) (node (node (lf 1677893641) (lf 125356540198966) (lf 1677893641) (lf 1677893641)) (node (lf 450601) (lf 8560199061995336056858) (lf 450601) (lf 450601)) (lf 105785658228184424395685918) (lf 3424565)) (node (node (lf 999903581619609754) (lf 123159530176596) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8338874188302428700867) (lf 8560172060188781084734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127558718603460) (lf 3309929))) (node (node (node (lf 1188972293469052932) (lf 6862945485923151052828) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128104984289447) (lf 882780298319003656) (lf 128104984289447) (lf 128104984289447)) (lf 1712335) (lf 958563)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 7969903248337021779988) (lf 132503030849705) (lf 132503030849705)) (lf 135804250415303) (lf 3260681)) (node (node (lf 32437673631771) (lf 123157785346106) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 8191210140623480274976) (lf 105015911276699) (lf 105015911276699)) (lf 140202699579551) (lf 3522881)) (node (node (lf 1008894837821505688) (lf 128657491050586) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1026937276495052932) (lf 127008828350631) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 1277980) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 6493920523659648335884) (lf 129205167038635) (lf 129205167038635)) (lf 123709085556881) (lf 2023603)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 909818389160312854) (lf 12282405043) (lf 12282405043)) (lf 119311441764505) (lf 3277079)) (node (node (lf 981886983818403986) (lf 139652204838996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 69823216705591) (lf 972874282441244708) (lf 69823216705591) (lf 69823216705591)) (lf 123710025179345) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 666609718516678668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1035945575865442498) (lf 132506789388457) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 9371765728147973521432) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 855780694075883568) (lf 127005875298467) (lf 127005875298467)) (lf 1679437) (lf 16175128783)) (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (node (lf 11879686285) (lf 7969714092754625363980) (lf 11879686285) (lf 11879686285)) (lf 14430134419) (lf 16577650871)) (node (node (lf 10256777044239291973655) (lf 131953475846196) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 7986470967) (lf 999883785980117018) (lf 7986470967) (lf 7986470967)) (lf 122060489244826) (lf 3260711)) (node (node (lf 2080595991) (lf 2080894) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8560172049193664806954) (lf 4765294659) (lf 4765294659)) (lf 15504007363) (lf 3408225))) (node (node (node (lf 9463472261) (lf 9371909843336049639448) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 720650709317632008) (lf 57727112241161) (lf 57727112241161)) (lf 112713499443340) (lf 1974385)) (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 7969687075554907602964) (lf 12819226791) (lf 12819226791)) (lf 117112082825364) (lf 3187075)) (node (node (lf 5972893705) (lf 139650191573046) (lf 5972893705) (lf 5972893705)) (node (lf 335897) (lf 765699900402073632) (lf 335897) (lf 335897)) (lf 123710025195679) (lf 3309881)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (node (lf 55531042021381) (lf 8191327250706466537534) (lf 55531042021381) (lf 55531042021381)) (lf 15571132612) (lf 3457387))) (node (node (node (lf 756688309946753156) (lf 94568469331996) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 127555161366694) (lf 6494019600652427411464) (lf 127555161366694) (lf 127555161366694)) (lf 14966972615) (lf 974947)) (node (node (lf 945853788618653843) (lf 131952938975276) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 132503030800529) (lf 8560289130689348747284) (lf 132503030800529) (lf 132503030800529)) (lf 999917878962176198) (lf 3195149)) (node (node (lf 87421711769747) (lf 131953878499386) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532085) (lf 7969903254934091546656) (lf 1532085) (lf 1532085)) (lf 9371954918371161129118) (lf 3162439)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 56630687883331) (lf 135805189808295) (lf 3391869))) (node (node (node (lf 918820095555379332) (lf 116558702215196) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 7453151215494289850380) (lf 129205167022243) (lf 129205167022243)) (lf 1008921229322190992) (lf 135255098540210)) (node (node (lf 117108257235077) (lf 8043735278220454035508) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 855780690384781334) (lf 12282388643) (lf 12282388643)) (lf 1008925627905638552) (lf 3244315)) (node (node (lf 18143888236557) (lf 125358956118106) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866551) (lf 1044942872669356068) (lf 140200551866551) (lf 140200551866551)) (lf 123709958062288) (lf 3391829)) (node (node (lf 56627600613411) (lf 76974068629516) (lf 56627600613411) (lf 56627600613411)) (lf 12175328513094859710530) (lf 131957033582760) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 112160387203096) (lf 1597573) (lf 1597573)) (node (lf 1035927981531660455) (lf 936856482887630916) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 44535388872717) (lf 15772475599)) (node (node (lf 2214731789) (lf 125355600674856) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7969741114352389636108) (lf 3288719399) (lf 3288719399)) (lf 46734814781461) (lf 1007707)) (node (node (lf 1677910037) (lf 128655075131446) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 7969759136447480545306) (lf 135802505322663) (lf 135802505322663)) (lf 1826911) (lf 3195179)) (node (node (lf 6375596055) (lf 123158993305676) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8191210149419573297200) (lf 13624713411) (lf 13624713411)) (lf 8634112179769926238370) (lf 3375461))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 6493947543058389352456) (lf 2751766537) (lf 2751766537)) (lf 5436465223) (lf 202317723467824)) (node (node (lf 14027071633) (lf 116559775957036) (lf 14027071633) (lf 14027071633)) (node (lf 3288719405) (lf 999880487445233684) (lf 3288719405) (lf 3288719405)) (lf 52232775721031) (lf 3260675)) (node (node (lf 119307817394313) (lf 1523770) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909034) (lf 7010510433512864399392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140202833862863) (lf 3473723)) (node (node (lf 88521357631641) (lf 125358687682646) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 8560289157077627813956) (lf 125908377182403) (lf 125908377182403)) (lf 13208400238163494748198) (lf 3441009))) (node (node (node (lf 92369178460297) (lf 9371756723147742019612) (lf 92369178460297) (lf 92369178460297)) (node (lf 127555161366664) (lf 8560081958509419560968) (lf 127555161366664) (lf 127555161366664)) (lf 62128917192781) (lf 1007699)) (node (node (lf 46731190542357) (lf 9371765743541136310324) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026295952) (lf 999883785980035094) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1108007568553951430) (lf 3211535)) (node (node (lf 120409073885339) (lf 1671244) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482909) (lf 999890383049900068) (lf 1482909) (lf 1482909)) (lf 53332690018385) (lf 3293511)) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (lf 1468229559387799623) (lf 57731273498665) (lf 3506557))) (node (node (node (lf 253969) (lf 125354795368476) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 8559955859918876213260) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728595) (lf 2023543)) (node (node (lf 6641530511650192507012) (lf 8412679166894570913844) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6863008549520194945170) (lf 999903577189629974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 123159866671256) (lf 3391773)) (node (node (lf 1279039888305635340) (lf 126458870415456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 860289795624386718) (lf 1044957166320730148) (lf 860289795624386718) (lf 860289795624386718)) (lf 123709555343520) (lf 3277145)) (node (node (lf 10846928735012546469922) (lf 118755510910998) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 129206509478091) (lf 1630370142498865194) (lf 92369177608216)))) (node (node (node (node (lf 106663500726404) (lf 1245208) (lf 106663500726404) (lf 106663500726404)) (node (lf 2751782949) (lf 999917872787210328) (lf 2751782949) (lf 2751782949)) (lf 1495239061920055308) (lf 17114652879)) (node (node (lf 5435957257) (lf 8486466136592473571368) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8560081960708442816524) (lf 4228243495) (lf 4228243495)) (lf 12544308434414017740820) (lf 1720444884832141406)) (node (node (lf 48930482233367) (lf 116560447045686) (lf 48930482233367) (lf 48930482233367)) (node (lf 135252212596902) (lf 8191210137324945391642) (lf 135252212596902) (lf 135252212596902)) (lf 69825364451415) (lf 3457325)) (node (node (lf 14966595743) (lf 131955086458956) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8560226095687728234544) (lf 14161600707) (lf 14161600707)) (lf 13134604255219359170628) (lf 3506533))) (node (node (node (lf 22541666164741) (lf 128653061865496) (lf 22541666164741) (lf 22541666164741)) (node (lf 7046832169) (lf 7969714090555602108424) (lf 7046832169) (lf 7046832169)) (lf 6375989319) (lf 16174948529)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 7969849205141493235732) (lf 7583703081) (lf 7583703081)) (lf 122610110882003) (lf 3383707)) (node (node (lf 118757524668552) (lf 117660227125306) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819325099) (lf 8191147090228696973344) (lf 12819325099) (lf 12819325099)) (lf 122610245099679) (lf 3309887)) (node (node (lf 123705863938201) (lf 139652339056726) (lf 123705863938201) (lf 123705863938201)) (lf 125908377182341) (lf 15638257831) (lf 3424627))) (node (node (node (lf 9887797112474236461060) (lf 112160655638556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10994736874783114616866) (lf 5903624713299868942348) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 123709085573325) (lf 679987)) (node (node (lf 86321931657363) (lf 112162266251316) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 96760244764694) (lf 3959857203) (lf 3959857203)) (lf 53332287348761) (lf 3326223)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 1044928579017981988) (lf 4228341815) (lf 4228341815)) (lf 1585320401457315920) (lf 3342667)) (node (node (lf 1017911383730471075) (lf 139653412798566) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 117661570228418) (lf 1621353597059760168) (lf 3408255))) (node (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 792710503452557324) (lf 26941055131661) (lf 26941055131661)) (lf 5839151171) (lf 7986798679)) (node (node (lf 7822230220957683957892) (lf 9371927873127721943092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 972891874627551254) (lf 3557072917) (lf 3557072917)) (lf 12765696389844703002650) (lf 3522845)) (node (node (lf 88521223397517) (lf 1867876) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019320927797406) (lf 7453340380972290916390) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7181492323) (lf 3440987)) (node (node (lf 10847144912193109418018) (lf 792721503199559712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 120410416439491) (lf 15772246187) (lf 94568200896536))))) (node (node (node (node (node (lf 548869) (lf 9371756720948718764056) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 972868787232243750) (lf 127005338443943) (lf 127005338443943)) (lf 1053962173398221003) (lf 16175161551)) (node (node (lf 1695889) (lf 94569274638376) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 8559982881516640485388) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14295916691) (lf 17114783927)) (node (node (lf 10256632915856673923090) (lf 126455917625396) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228309043) (lf 7969714100451206758426) (lf 4228309043) (lf 4228309043)) (lf 122610245001371) (lf 3162407)) (node (node (lf 2214846491) (lf 1917034) (lf 2214846491) (lf 2214846491)) (node (lf 401441) (lf 7453340383171314171946) (lf 401441) (lf 401441)) (lf 15369789635) (lf 3277151))) (node (node (node (lf 2483134469) (lf 8043744270026546003992) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 6493884492663606050824) (lf 57727649128487) (lf 57727649128487)) (lf 114362968260804) (lf 1144046262452601006)) (node (node (lf 10805715085) (lf 126455112319016) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 720657306387398676) (lf 11745452199) (lf 11745452199)) (lf 118761551708356) (lf 17114587327)) (node (node (lf 2214797321) (lf 126456051843126) (lf 2214797321) (lf 2214797321)) (node (lf 450585) (lf 7969930273233320935450) (lf 450585) (lf 450585)) (lf 123710025195735) (lf 3506485)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7969903271426765963326) (lf 1613893) (lf 1613893)) (lf 15571132642) (lf 3359083))) (node (node (node (lf 1188972293469110281) (lf 8264898035527627112476) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104447402121) (lf 1044909887320260616) (lf 128104447402121) (lf 128104447402121)) (lf 13893198023) (lf 958547)) (node (node (lf 14161191059) (lf 125355869110316) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 7969930269934786052116) (lf 97318390276241) (lf 97318390276241)) (lf 122609976631495) (lf 3293449)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 7969876233336327274528) (lf 105015911211163) (lf 105015911211163)) (lf 9371954918371161194702) (lf 3547567)) (node (node (lf 1008894837821505680) (lf 131956025983066) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670172895966150788) (lf 16577781959) (lf 3187075))) (node (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 7010429357724455305228) (lf 102816082649251) (lf 102816082649251)) (lf 132505178579089) (lf 1859795)) (node (node (lf 86321931657349) (lf 128654940913716) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170915) (lf 792726996127137814) (lf 12148170915) (lf 12148170915)) (lf 123709622509721) (lf 3293463)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 96114251522628260181950494) (lf 1044931877552914468) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123710025179297) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 666609718919331852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1663051) (lf 131957033582820) (lf 6198808653873847435288)))) (node (node (node (node (lf 1161964990027153412) (lf 7822257240352062128152) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 127005875364007) (lf 936845487368699952) (lf 127005875364007) (lf 127005875364007)) (lf 44535388921925) (lf 17114734799)) (node (node (lf 113261375897744) (lf 8633913988392851816488) (lf 113261375897744) (lf 113261375897744)) (node (lf 96768634470540) (lf 792710503452672012) (lf 96768634470540) (lf 96768634470540)) (lf 14698569923) (lf 1144050110474928310)) (node (node (lf 10256777044239291965458) (lf 139650057355316) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3691307031) (lf 6494001596149522546714) (lf 3691307031) (lf 3691307031)) (lf 122060489179290) (lf 3309863)) (node (node (lf 4228112411) (lf 116561923440716) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7969903260431649685546) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3440993))) (node (node (node (lf 10000343173) (lf 8265123213309972791320) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 792708304429301768) (lf 3288670245) (lf 3288670245)) (lf 114362968211596) (lf 62129454063665)) (node (node (lf 11879456905) (lf 98967589650476) (lf 11879456905) (lf 11879456905)) (node (lf 1433767) (lf 6493974571253223391252) (lf 1433767) (lf 1433767)) (lf 118761551593620) (lf 3195139)) (node (node (lf 88520954912905) (lf 112162668904506) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405152774043533336) (lf 792721498568949792) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 123710025162959) (lf 3359035)) (node (node (lf 6509830173) (lf 139652204838996) (lf 6509830173) (lf 6509830173)) (node (lf 11953940561512599404548) (lf 8560199085085080240196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1892455) (lf 3285391))) (node (node (node (lf 83572548509828) (lf 8043591149838238384156) (lf 83572548509828) (lf 83572548509828)) (node (lf 1044931881915957384) (lf 7674638242969750470664) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1695943) (lf 974931)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 792718200033984534) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108007568621101266) (lf 3244301)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532077) (lf 7969930276531855818784) (lf 1532077) (lf 1532077)) (lf 9371954918370892693662) (lf 3211591)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (lf 1468220762757849154) (lf 9076843046387410583718) (lf 3416479))) (node (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 7674512144379207122956) (lf 837765199746654370) (lf 837765199746654370)) (lf 1080978823360118928) (lf 958565)) (node (node (lf 117110136316053) (lf 8412670159695316156468) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 972874282441244694) (lf 12282388627) (lf 12282388627)) (lf 1008925627905638552) (lf 3293467)) (node (node (lf 15944730714125) (lf 126458467762266) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866527) (lf 972888576092618788) (lf 140200551866527) (lf 140200551866527)) (lf 123709958062240) (lf 3424597)) (node (node (lf 56628003282983) (lf 972854493581082636) (lf 56628003282983) (lf 56628003282983)) (lf 12175328519692063694914) (lf 131957033566376) (lf 9371648634557661675544)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 972886379418288198) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1495239061920104516) (lf 15772475567)) (node (node (lf 5435957261) (lf 1376296) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 7969759128750899150860) (lf 4228259887) (lf 4228259887)) (lf 48933972254741) (lf 1007675)) (node (node (lf 48929945346069) (lf 1490998) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465887019174) (lf 7969786158045244817434) (lf 104465887019174) (lf 104465887019174)) (lf 53332690034775) (lf 3244331)) (node (node (lf 6375858207) (lf 125358016593996) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8560145030894435418160) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 3391845))) (node (node (node (lf 13221666949) (lf 9371954879332323426328) (lf 13221666949) (lf 13221666949)) (node (lf 7046766629) (lf 7969687068957837836296) (lf 7046766629) (lf 7046766629)) (lf 6376005711) (lf 1657386792259289136)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 7969741118750436147220) (lf 3288703017) (lf 3288703017)) (lf 52232775720983) (lf 3293443)) (node (node (lf 87971199090824) (lf 139650460008506) (lf 87971199090824) (lf 87971199090824)) (node (lf 11585104751532957909018) (lf 7969741125347505913888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140202833862815) (lf 3506491)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 8560289163674697580624) (lf 125908377247941) (lf 125908377247941)) (lf 128108608643271) (lf 3457393))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8191327221019652587528) (lf 1400875) (lf 1400875)) (lf 12396716465226540220432) (lf 1007667)) (node (node (lf 46732801155093) (lf 7822257255745224917044) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961228892078224) (lf 855771894291628054) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1777753) (lf 3244303)) (node (node (lf 102815008776339) (lf 139651667968076) (lf 102815008776339) (lf 102815008776339)) (node (lf 1417373) (lf 1044926379994693668) (lf 1417373) (lf 1417373)) (lf 53332690018337) (lf 3342663)) (node (node (lf 15235080355) (lf 128658162139236) (lf 15235080355) (lf 15235080355)) (lf 12027736550504854511682) (lf 62129454243881) (lf 3539325))) (node (node (node (lf 385041) (lf 126454307012636) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 693631310174011404) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5839167571) (lf 8523800679)) (node (node (lf 7822122132367603810436) (lf 117659824472116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 936856480001851414) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3440925)) (node (node (lf 1279038238836817932) (lf 1835104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196298414) (lf 7453250308979743342630) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1859683) (lf 3342681)) (node (node (lf 10847144907794660253730) (lf 720660610626617370) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 120410282221763) (lf 13355992207350703931434) (lf 7822194189957278826520)))) (node (node (node (node (lf 1089541) (lf 112160387203096) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1044953869060997208) (lf 22542605918217) (lf 22542605918217)) (lf 114912724082885) (lf 17114652847)) (node (node (lf 3288604689) (lf 117659019165736) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 7969849200743446724620) (lf 11879702699) (lf 11879702699)) (lf 12544308436063486509076) (lf 1720444884832141374)) (node (node (lf 1677910025) (lf 117659958689846) (lf 1677910025) (lf 1677910025)) (node (lf 135252682399910) (lf 7674728324857902694426) (lf 135252682399910) (lf 135252682399910)) (lf 105784551419033653416149022) (lf 3522861)) (node (node (lf 12819095707) (lf 139651667968076) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8191327243009885143088) (lf 15235342531) (lf 15235342531)) (lf 13134604255219359170596) (lf 3539301))) (node (node (node (lf 9740061028098951421956) (lf 9371999915328597213208) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 747672307484622856) (lf 57727649128457) (lf 57727649128457)) (lf 14027448523) (lf 132506789224625)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 7969876226739257507860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311441748167) (lf 3178761)) (node (node (lf 118757994471560) (lf 8634058113476532584506) (lf 118757994471560) (lf 118757994471560)) (node (lf 12819325083) (lf 8560081971703559094304) (lf 12819325083) (lf 12819325083)) (lf 140202699612367) (lf 3350935)) (node (node (lf 123705863938193) (lf 123159932829786) (lf 123705863938193) (lf 123705863938193)) (lf 1026937276964839618) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 9887797121270329483268) (lf 116558702215196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10994736881380318601250) (lf 666609713080860684) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 132505178595533) (lf 111830139851395718072385586)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 114354578292758) (lf 3557187619) (lf 3557187619)) (lf 53332287332377) (lf 3162391)) (node (node (lf 837756402579759250) (lf 128657088397396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341791) (lf 882802288551657508) (lf 4228341791) (lf 4228341791)) (lf 1585320401457315872) (lf 3457357)) (node (node (lf 55528357437477) (lf 131957099724906) (lf 55528357437477) (lf 55528357437477)) (lf 126457663250626) (lf 132506789404901) (lf 3441023))) (node (node (node (lf 647215) (lf 139648446742556) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 972854491231731724) (lf 24741897609229) (lf 24741897609229)) (lf 5839151123) (lf 7986798647)) (node (node (lf 7822230220957885309060) (lf 8412724202890844700724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716796102272647188) (lf 999917870841004054) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 12765696389844702937114) (lf 3178785)) (node (node (lf 88521223348365) (lf 139653278580836) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371806279240076607646) (lf 7674728331454972461094) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6913024067) (lf 3473755)) (node (node (lf 96218610196643) (lf 855771897982861344) (lf 96218610196643) (lf 96218610196643)) (lf 129207314800843) (lf 129207851638955) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 286739) (lf 6863008534118911098904) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 972870985852846122) (lf 127005875314855) (lf 127005875314855)) (lf 1053962173263995074) (lf 16175161519)) (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 6493974566855176880140) (lf 11879686315) (lf 11879686315)) (lf 14698602707) (lf 16577781975)) (node (node (lf 10256777031044749778962) (lf 128654940913716) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228309031) (lf 792718200034066458) (lf 4228309031) (lf 4228309031)) (lf 120410684874907) (lf 3211559)) (node (node (lf 2214846487) (lf 139653681234026) (lf 2214846487) (lf 2214846487)) (node (lf 175926021586976) (lf 7969849217236121141290) (lf 175926021586976) (lf 175926021586976)) (lf 15369789603) (lf 3318163))) (node (node (node (lf 2483200005) (lf 8265105198911463276568) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 7969660047360073564168) (lf 2751782921) (lf 2751782921)) (lf 936861435992506508) (lf 1144046262184165550)) (node (node (lf 11879456909) (lf 128654135607336) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 972858889278242836) (lf 12819226795) (lf 12819226795)) (lf 118761551708308) (lf 140204243140798)) (node (node (lf 48930482233353) (lf 128655075131446) (lf 48930482233353) (lf 48930482233353)) (node (lf 434217) (lf 8560226083593100328986) (lf 434217) (lf 434217)) (lf 123710025195727) (lf 3522869)) (node (node (lf 2214830105) (lf 126458065109076) (lf 2214830105) (lf 2214830105)) (node (lf 55531042021443) (lf 7969930293024530235454) (lf 55531042021443) (lf 55531042021443)) (lf 127558718603460) (lf 3391851))) (node (node (node (lf 92919001325701) (lf 92369446043676) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 6494001586253917896712) (lf 128104984289417) (lf 128104984289417)) (lf 14966972619) (lf 958515)) (node (node (lf 12013756563) (lf 126455380754476) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 8191291198819703324692) (lf 132503030833321) (lf 132503030833321)) (lf 135804653068487) (lf 3326217)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 102816351084699) (lf 8560172043696106668064) (lf 102816351084699) (lf 102816351084699)) (lf 8265145767599913156766) (lf 3178821)) (node (node (lf 1008894837821472912) (lf 139652607492186) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1026937276964839556) (lf 16577781927) (lf 3219847))) (node (node (node (lf 112711552835717) (lf 8043735265026314502172) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361715875) (lf 7231790286609372577804) (lf 129204361715875) (lf 129204361715875)) (lf 132506252353681) (lf 1859763)) (node (node (lf 117108525703317) (lf 1474612) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 909820588183601174) (lf 12148170899) (lf 12148170899)) (lf 123709622493337) (lf 3326231)) (node (node (lf 1286173) (lf 1753174) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 972881979022753828) (lf 105015911309487) (lf 105015911309487)) (lf 123710025113761) (lf 3342673)) (node (node (lf 88255274414891845003001860) (lf 720652914045222924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 50033081294923) (lf 1080992019110461608) (lf 6862891440528599253016)))) (node (node (node (node (lf 1204357) (lf 102264782405656) (lf 1204357) (lf 1204357)) (node (lf 819750800968704162) (lf 972881981371777086) (lf 819750800968704162) (lf 819750800968704162)) (lf 44535388921869) (lf 17114734767)) (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 972854491231846412) (lf 1433647) (lf 1433647)) (lf 14698569875) (lf 1040507)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 7969741122048971030554) (lf 34638307581975) (lf 34638307581975)) (lf 120410617757850) (lf 3326247)) (node (node (lf 6375596059) (lf 117661435084876) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8191327239711350259754) (lf 5033746499) (lf 5033746499)) (lf 15772442819) (lf 3490145))) (node (node (node (lf 13221568645) (lf 119856968712216) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 972852292208476168) (lf 26940786647049) (lf 26940786647049)) (lf 1695823) (lf 202317723664464)) (node (node (lf 14026940553) (lf 100067101294636) (lf 14026940553) (lf 14026940553)) (node (lf 1564847) (lf 7010483405318030360596) (lf 1564847) (lf 1564847)) (lf 1761367) (lf 3227907)) (node (node (lf 119307817394325) (lf 116560715481146) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 972865486348124192) (lf 1531963) (lf 1531963)) (lf 140202833862871) (lf 3391803)) (node (node (lf 6509830169) (lf 119861129461846) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 7969930296323065118788) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903) (lf 3375473))) (node (node (node (lf 92368641532036) (lf 8412526031313100505116) (lf 92368641532036) (lf 92368641532036)) (node (lf 127554691580040) (lf 7969786148149640167432) (lf 127554691580040) (lf 127554691580040)) (lf 1827023) (lf 974899)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328744) (lf 855768595756695574) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1108004270019068102) (lf 3293453)) (node (node (lf 102814874558611) (lf 119860458373196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532061) (lf 8191327234213792120864) (lf 1532061) (lf 1532061)) (lf 9371950412022486253726) (lf 3227975)) (node (node (lf 2886000675) (lf 131956428636256) (lf 2886000675) (lf 2886000675)) (lf 1468229558850871362) (lf 1908841) (lf 3441021))) (node (node (node (lf 918828892453732493) (lf 119857237147676) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 7969660049559096819724) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1080987069898670224) (lf 958549)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 909831583300042774) (lf 12550824099) (lf 12550824099)) (lf 119311374647448) (lf 3326235)) (node (node (lf 18143888187405) (lf 131956025983066) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 999913472794427428) (lf 140200551833775) (lf 140200551833775)) (lf 123709957996704) (lf 3490133)) (node (node (lf 56628540153895) (lf 972858891627593748) (lf 56628540153895) (lf 56628540153895)) (lf 113813212455107) (lf 1925227) (lf 6862945483724127797272)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 972888578441543754) (lf 1384489) (lf 1384489)) (lf 1495239061920104460) (lf 17114685647)) (node (node (lf 2214731785) (lf 112161460944936) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8560054939110678544396) (lf 3154468903) (lf 3154468903)) (lf 12544308436063486623812) (lf 25502367860)) (node (node (lf 18143619768329) (lf 8412634131997808754742) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161190) (lf 8560081968405024210970) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 69825498701915) (lf 3309867)) (node (node (lf 10805829787) (lf 126457528238156) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 7969903263730184568880) (lf 15235326147) (lf 15235326147)) (lf 57731139264581) (lf 3424613))) (node (node (node (lf 882786900221427845) (lf 125354526933016) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727112224777) (lf 720650709586149384) (lf 57727112224777) (lf 57727112224777)) (lf 5302214727) (lf 16175145169)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 7969759133148945661972) (lf 62125695672361) (lf 62125695672361)) (lf 48934106488855) (lf 3318163)) (node (node (lf 972865490711117960) (lf 112162668904506) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11585104751532957843482) (lf 7969759139746015428640) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 122610245099727) (lf 3522875)) (node (node (lf 123705863954585) (lf 128657222615126) (lf 123705863954585) (lf 123705863954585)) (lf 117111747289221) (lf 128108608643239) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 7822257242551085383708) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 666609712141336588) (lf 58827831877675) (lf 58827831877675)) (lf 101553901350691461298487312) (lf 811091)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 972865486348091414) (lf 1466419) (lf 1466419)) (lf 53332287348821) (lf 3260687)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (node (lf 102266662387868) (lf 882798990016725028) (lf 102266662387868) (lf 102266662387868)) (lf 53332689952801) (lf 3162443)) (node (node (lf 12013887651) (lf 139653278580836) (lf 12013887651) (lf 12013887651)) (lf 118211393151171) (lf 62129454227497) (lf 3359103))) (node (node (node (lf 647185) (lf 128653330300956) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 76968230043660) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 8523800663)) (node (node (lf 7822230220957885309074) (lf 8412697181293080428596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187621) (lf 1044942872669356054) (lf 3557187621) (lf 3557187621)) (lf 52232909840411) (lf 3473693)) (node (node (lf 1279039888305586188) (lf 139653010145376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1144019321196298398) (lf 7010555472807673069606) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 6913040483) (lf 3359067)) (node (node (lf 10847144912192706764834) (lf 855768599447978010) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 129206375243971) (lf 15772442827) (lf 7895981166252251250712)))) (node (node (node (node (lf 872488965) (lf 8412670144302153367576) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 5460866824533992112136) (lf 57727112241189) (lf 57727112241189)) (lf 114912724082829) (lf 1144046262452797646)) (node (node (lf 5436088337) (lf 119858042454056) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 7453367388276404027404) (lf 11879702695) (lf 11879702695)) (lf 119311307530389) (lf 14093884496544902398014)) (node (node (lf 48929945346057) (lf 119858981978166) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 8560172040397571784730) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105785658228184424664186910) (lf 3178801)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8560262124484747264048) (lf 14161633475) (lf 14161633475)) (lf 13134604253569890156580) (lf 3408231))) (node (node (node (lf 1188963496839159812) (lf 131951596797976) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7046766601) (lf 765686706262540296) (lf 7046766601) (lf 7046766601)) (lf 14027448519) (lf 132506722107568)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 7969885233938512265236) (lf 97318524526761) (lf 97318524526761)) (lf 122610110881991) (lf 3211529)) (node (node (lf 972865490711117960) (lf 119859250413626) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550824107) (lf 7674701306558673305632) (lf 12550824107) (lf 12550824107)) (lf 140202699612319) (lf 3375425)) (node (node (lf 123705863905425) (lf 125358956118106) (lf 123705863905425) (lf 123705863905425)) (lf 954875284410613892) (lf 15504007367) (lf 3539315))) (node (node (node (lf 112709673787525) (lf 125354795368476) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 6124985642184786214924) (lf 102815948431523) (lf 102815948431523)) (lf 132506252353743) (lf 2023651)) (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 118753161674774) (lf 3557187603) (lf 3557187603)) (lf 1549291054346977304) (lf 3211543)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341883) (lf 891809487940616228) (lf 8523341883) (lf 8523341883)) (lf 1585320401457250336) (lf 3490125)) (node (node (lf 55528894341157) (lf 139653681234026) (lf 55528894341157) (lf 55528894341157)) (lf 126458200121538) (lf 128108608659625) (lf 3473791))) (node (node (node (lf 1216014783430770704) (lf 94569274638376) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 26941055082509) (lf 6493947545257412608012) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 7986667575)) (node (node (lf 30238650343447) (lf 123157382692916) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170901) (lf 720660605190799386) (lf 12148170901) (lf 12148170901)) (lf 12765696388194831515674) (lf 3211553)) (node (node (lf 10805813389) (lf 131956831289446) (lf 10805813389) (lf 10805813389)) (node (lf 516145) (lf 8560172046994641551398) (lf 516145) (lf 516145)) (lf 6913024035) (lf 3490139)) (node (node (lf 100616656707747) (lf 972865488294707232) (lf 100616656707747) (lf 100616656707747)) (lf 129207314768067) (lf 129207784521898) (lf 6862999526919656341528))))))
set_option maxRecDepth 524288 in
private def p28613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5419c43378d2a0cda19ac6950669125e33784968d3b1a3c34e46a18d1e1a822d0c66d0b41166e336859a8b3b19b42ce47a58f861eea3d0c7c30f411e5e3e187968f231f343e546f38f9a1bca357c7c10d5d1d5e3e28c9e8d531f1435447458f8a1d5a3a1c7450e851cde3a287368e4f1d14393471d8e8a1c7237dc7450df51e3e3c8878e8eff1e443bf476f8f221dba3afc7910ebd1be63c886f88f471edc3d5475d8f6e1d723ccc7b70f311e263ec87a48e7b1cf43c447758e7a1dd23b3c73d0ecd1e1e3c387a28e571e1c39547858f5a1e123b9c7ad0ee51ca63d687288d5b1f1c35647498f8e1d22381c7c70e051a5e3ea86968f9f1f4c34b47cb8f961a5a3e4c7c90d2d1efe3e886968f7b1f3c34b465d8f7e1972359c7bd0cb90036359800c8d5f1abc00646ad8d5a0032354c6a90019311605f8c44990f1a4c643469f8d1e1a7a5fdc39917f533460178456999f163c00d471b8f6e1c6a64dc0a50381322e0c6830f191531862b281c28eb7088c3ad4c318a961534571c4870a1d1cee3c3873a8eb7026464d4739861a3102384c29b031a0cc461883650e121f0439c470d860e0c2457146fd8e7a1d6a35ac00d0d6a1c32368c09d18c2156437e86d0999b067c6604ccb8182006a5efc02f17bd1b5e055804c80ff1b5c03f4c6188623182664c4e50099331e05a8cc5887e0232660c0b50d931104046405d8d920172370c247009d1b5603f86d10daa1f143e086bd0dc200f46608104998715942674cc1842e0c0c1074cbf8e961af265ec6e90e9932ee14b8c30997302d465b47598f8e1d6265bc29d01190b26164808c989b01fc6268106996b00fc659c005079932c614f808c995b06346564caf8aa21162656c0bf19570c3c6314ca9803e0172653c431071e0f3a652cca500fd1d863b08454994b1b54651c6c100811b6e36d807e9943045c0834c9f8da201fa64ecc3503e9326e08e8c40993318f41694c97843a008401e4c95822e025c11182931881324e011803e9923155c22c4c8f8c560b4a620cc550f0e1c340f980070006310262ac6c50dca315238bc7870e2d1d5639e8754991b18e416946c98d9201fa369c6d300fd2fae03f845917d61b42645c0bf020932261988258990f11e428a84fa990b0674641c2a106f132060ce831e98ff1f6c397c7cd0e5d1b3e38b87870d9d1ad63c386b498fb0a7c10747798fb61f343bc4c7b989e1c5236cc6d900fd1dae3e6876a98f3080c18b472d840e0c5a35dc6bb0e591a7e33b85190d3d31de0ce837c98eb0b841b1833482fb02940be4c739182146c45f4c7188860232637c44f0a9531b601680508d6f028c35b4c6b810230b2388c7c50e2131a62b184ce98cf1f043844c658e021b063e086c098c701fc626810c98c3028403f4bd38fb21cb22b4c0b30ad2071a365c7c70d951c7e38f82bc8f73197434b8bd30f71312634f87d78d2e2f4c3eb471397821e4a382c7c70e251b2636887c50d911ade01580688d571c1438686ab0d6e1af43a98c4898bf1b5403f4c49989201023a7c7c10e9d317638687870ea5316e223854e98b3073c0fa4c57871e12e41ea4c2f823a30ba602c02d18091ac604c8239023a01fc36886d50d561ac435e86e118ab00f4000810498a710f40464c51989a01fa625cc4b00fd313e3e086e0989b1b843e086d498971b5c60081048e431adc3904c49800a0f3a0bec17d18591b763e286dc988f008404b8117185f00f403f8c2f0d7930f661e8704988b062c0824c438f8a1c12374c7c70dd11d2e3e2874a8dfb1aac37e81b08dc71b8c3d6870a9883041401e8c3f8dba30f63e286bc83c70bec01381e298771adc3864c3985560c6a61bc7db0f4f1f343d34c358e1a01fc35b86d898670a9c1384c31839e07ca38fc07f0e3e30be3e286d0985b00c403447b58c621ae635c87b497cb00bc5f2437788a210921bac377010e0dd2615c1d303aa19aa030c061085930a60a28170984b06841bc808b0a991cfe34b855f184a1f2a35dc6bb0e7d1e362ae866f08ea1e343b68498984f19e434f4c258f9a1e2a611c47f09c6308607384a6983f1a3c34f47bb8f76197260ec6f50edb1f0c3b647778eee1f643784c1b818e19aa60cc77f0f221cd260bc7d90eed305605882cc9827304433547238f861c8a608c015002e164a607c2a704d93036152826e88e30fe4212446988d202142384c0b801e005c1df44d187321342604c44507321022603c3dd0d0e0f6a602c0ab025a0132601c75118031eb43714bff8cda16845fec6970f2e1f0c3e74bfb888a0f6a5fcc44708112fde31f82a317eb113c0464bf3818a12425f8c65f0cca13323c1c19b0a8d115e05581330099072621a84570a461d843e287828387072404081c297df02c41684bed8e962fae3e2876089a3111420044cb89a219842654be9899a132c3438be697bb0e4c5ee4be7887e15261c883dc8a8b1524044854497cb02bc0274be38336159c220854a97c310fc1ee4bdf815e01325eec41d087a10025edc43f07b52f6634983e917af13e45eac6970eee2f4e3ec87c897a30aa41384bcf83a209b23cac7cd0f292f361408bcb8d2e1c6c3db87d0979319a43308bc7840e0c6a5e2c69307d213fa5e1c5c917712f063ec87d6977f120c242801a977b0ae431a4bbb8d2a0b841ad8332977307441528214976f1a4c28a847909f1) (q (ReplayFast.packedGroup 6 0x14246d284d29c5306646e344938cae124c2cf4e2787f210aa20dc0570f7e1d7420d4e258d161322711c579078f0f1c2f84c278a2e13e23d5cc270f5538862bd85f09c3f05dc60e849a9c3b139c6cd4e1b806601c270cc66f05c20d8c5444e178aee19b43dc4e1588a6311a709cdc90ab9384623f852f1c1f1a0c2664e0d97821a72359c6b31c171dbc24b4e0989c236320bac1750d2d381e1f484f8970b11dc24c4ae784ae0fa45738b8496eb1a546bd4ae795ce0c3c5ba4e058af2095c1f485f49c0711fc27184a69c031b0c00f803c8c5f1efc35c862e8e671e8c3994dff8f6a1efa6fec7bf0f32166a6a4c4371a9137ee2c0866a9beb355c2f947d78fae1a72319c7bf0d7218ca67ec4e50f292a2634a8cfc95032a245404b03957605b454e4a899bea2abc0b68a8895032a045814df98a2e13ea6fbc4771af92aa66bd84968f2b14bc2b646518f2a1e44328859c95032aa40b78a809beb05a40b58a649be705b45454df1854a07441084def88fe129426684cf089615226f6c68f1bd71e443ed8de099fb095c67e41d783ae07643354da19b420d540354de98aca15326f3c0bf1899047e08f810a9bcb154c2914de3833a0d140ae4de18cea1a726efc0b1033202326eec0b11bb7066c0464dd9889a0f826ebc63d087e11b26eac0171b862efc07a4dd38af2167a6e8c40f081a299a69fcd3f0799373e537811f14ad1de63bc84fa9b9b02cc0528a6c997f10cc65f83d28b7f0e742df83dc9b97172410a4dc98f1e1f3a6e3c2a70119371605d80bf14b1370e2c58dc18d1219aa6dfc08501061a94312425b8522073413c825a9b7b022c0428dbb842236e6008804e9b6f12fc22583e09b4b11146d24c51830e31440854db5833a0d14153837285ab0d1460742cf85aa020c1674db38aee16726d8c47509ae12623eec4750fb936be34f8dad8aba36ae3c787e08fbb135c34f84990eda1f726d4c4870a1503f6060815c81ef03f400780f68de71bcc3c54da7890212926d2c39907b90f1e2cd87970f510ef61de8013078d368e3df86b90c693686054806c9b3f197c2d24d9d8cce16a26cdc481094d366624084aa9b2f1a2c2694d9585c6360a6c9c47f095136463df87a30be9363e33285a49b1b11fc2534d8b85c60c0238cc7890e3136261fc850e9b0f0ed42d44d8588c215ca6c1c68b06313606289850a9aff13542b54d7d893235ee3b787ce9af31db43984d7787f214226bac6f90f9d35ce2c3801a82eb1bec0ba477b8ef61db424c4d71854e0de26b7c7490ec503be07784aa9adb161c2c2801a9ad711442ad4d6989021422164c2c10591359e0de856e9acb183c306808d037a119c2b74d638c1e02320dec1bd036a02326b0c1a50add0a0e15c82829abf0abc3114d5d81ae05d26adc3f907e2188a6acc661033a1a9a6abc7a30f7d35565e986f09aa7178c6a8c5830b492dee3e482db17a60ce2577c1ad02e51c36577870d061a2dea6a7c44108ce02326a6c4490c45352e23b84fe98ef0a9c1a28c7696371d3c62f4af3806601aa569c33106c92b3e2028409072610b20cac19503162bca0cac195159e064c58d4195832206340ca8ad29a1702cc6854af3831e06345794d49871e351e1e78cbf997e01026a2c19b01661b226a1c4b90f8a300c0864d418046026411e80409a7f32fc01f4d3d805601aa69dc2a30c76110c3114aef8e1a2bba69cc5371a6f121c2844d3586120412699c2cd05a218e412746ff80b21bfc0d84d31815a00bc3704d2f890e149428441798182065c0bc815c9a5b05740b080c90a111c5614b81cf06620c3c38a4d2b896a043202dc01f02d6016a667c591199d17162df85c50cd534a615082d09a4f14bc2b54d25873a0e6c3354d2386a603d212ec70504b932ee18780bb19761b8c0824d21844e32ea68fc0210085347663a83be9a3711fc2524d1997ee15aa38ac71504b9345e0e58c97187a07ca68ac44d07b9326605a8c989a2733ac19a4c9f852e327a688c6830a5e1a9a687c30d020934362c185a29a17159c0e24d09866206340a34cf7834233da683c0ad009934161c583cc9a0718140464d018eae1af402246ff8d961bfa67fcc75078533f6675833299f7002c1e74ce3889e338a67cc39107b533de1578bf499eb160c2ff4cf3861a3114678c6e303f1319663281b099c71a946714cef861a3112676c2db066533ae5e987c899d30e4425f83da99cf00641e04cb38eae1b6c35e875519660102672c4b902191d863ab876099c70abc3134c9f839e310c38881f3193e0972670c6a50a9d1f6622685488e2b1f6438a4cdf855e0dca66ec7430d2d336e1578cd9889a023266bc17f00d1335635282af06f5334e5fe859e995b0c34650ccbb0dc6311264fc303192b0cbc1b94c9187220f0263ac397072a19aa62bc03d187e3112624c7d70d35311e3e7878f0ab5309e3af87ce8fb3319c65d431d822e311218ac3150cc60c723eac1f918ba0f3a3e9c68f18911f46016804c8f9b061c62347cb886a32423e3c29b19591f1621c8c568f87061c65047c1830e32523ddc433079d1ede34a8c748f5b1a3c61345f58d2217d22f9c6910be517c634885f089fb1a4c27e44f98d2613e22cfc66d0b3d1eae229841485fb19c417e449d8cde127224dc66f0935126633784988d371a3c34d43338d2a0cca27fc69309fd13ee34984fa8673) (ReplayFast.packedGroup 6 0x19561a6834f02ea195434883e510ca106443946558cde0f94434884888330ea433787cf0f7a3b6c3af8797083209f46f941759ede0d340ba88e501ae0f94464899900ae25e4329c66f03be0ea4329841905fa1d7432a87be9c830e7c72041759ede05d27b8c7bf0f4638820bacf71069a05d220bc4730282142a0bacf730cde1a443e7876f0ebe1a5c37d80d707ca3dd402b8f6902ea105c0bb814108a20694285856f08e612642ac89c89eeb19bc1f2886913293dce1f28f6911893dc67b68f6f87423d9a7b6c3e51ed223827b5c0b505993da633788689ecf11242014f658f2e37ca7b1c6891d853d8634b80570df605da1d0c3a11ebf0e4c2d44f5d877e16a27adcf3b11dd3d5e3cd879d0e4e1dbc7ab82fc9e733ce44284f59864224827abc65b09353d563b7849c9ea71a242694f518742164a7a7c4510ad53d360a08da89e9716042ee85a48e4b123c0ad850a8ca71c94393876f0d2e194c24d4f4986d61a14353478d8a321e326bdcd7b09393d1e1d48e569e8b0ba46e14f438a32384a7a0c399088a100a79fc9011dce241a79ec4490c513cee190891a9e730c8442a4f378642247a443c8870646234279ac6910af23cce5fe859c90d31a442bc88689e63252443b814513853cbe341866a9e2b020c0428f149e5b10f42b54f2b8bca092a794c6770a361f4a793c409087a10b2768c01b01e63b42792c329106d3c8e06f80ca9e43193460f4ccb894a129c1c98cca81df0edc0774f1f8cda240260cc1790ad90ce660c83389e3b06741bc4f1b8652210278cc4890035125e24e849705f6124a78bc1b301193b3e1d084088c8b1dbc3cd464388920aa478a45f59d9e190c32285f50efa13fa767c7c91b22305c76741d983b2169278ac27500321022789c65b09313c464ef89c30d1e2f52721ce4308113c3e6ba81769e1b15dc2e88dfc9e1735ec24d4bd597aa3c02784c6750d353c1e05a82d29e0b0da418c483d865220f2781c29b0e711fb606b80d50fd93c0623b8c269dff2fcc3354efd891619aa77dc48b1b2d3be666e83869def0d7c4a24daf8a32135c1af81ad1b5d3bd619089229de70c8449347df8f461f7c34e4ef1877216a2777c7a50f513bb633788ee9dd7065c0e04d918d223642774c1ad0ac13b9e3368eda9dcb06b40b84aaf83a20a9413a4aad955a0dfc5574ee38106020413a801502b93b8626b89669dbf17743144edd832e071276dc6910af236425bdc69516f505d633780d702e93b6615486249daf1a3c34889088dff024c37f4cb5813632d239cc2270e71379621a8de4997f026c65f4def89c637ba6a1c1931a852b4e14c8ad29977064465d475b85261d6a3e8c0af0fa1391e0c78e469a57064c6954dd7816a375a6efc2a11bbd37a60cd8de89a6b064469a4c89853232223e5c09f0f953a3e0998e8e8c43067c3104ed58ba236ca6e5c2ad1b951eb61b087ac99ab068466a4da181523682685c19b1a151b8605686e0995302446544503833e140a5e7c2a5179d3b4e202840309023b461c984aa9d9f195c27f415382a61432766c44f1d970aa40464ce9889633a2764c4530ab53b1e33886950f7d3b160a98e9a9d870ba418b4ec18ba607746d94cd7814a335a75fc6670b993af604c86aa9d7719a418d4eb987160f4275bc0a900dd351e22482a90bf6188a355cd470d553ad60e5821b03e53ace22781a10d4a152a71fc1cf1c7d3ac634184870a721322757c5391b5137ce1d48dd296072c0c58c416f82de37cc5824123824628bc0898a269d5b19ec33b89da9d5702d405885709d5322542ea89809d4f1a2c18d4ea5934e0ea44cb4ea38ba22602281c0c90a053a8603e807b03e63a7e371810a9d3b072c14d81f29a7b028c69e4e9b8902142a74cc19f01f93a5e3358c751d2b163400d4e9387222f6a748c5b91a2930360e88c0c9d1f02ac0294e8d805216641d64621888e14142a5461f8c3e022c3104e8b853e08425f5c295014218b45f541e7839607cc0f387030e0d3a2601980689d0f136426d89a29cab02b472a4e8585b21ee26e4c477092d15866e485609d07061c04e8c4c9d03300c1ea4e7f892219aa0b7c16f02d22a0a73ec4e7038139ee0c98e798972041a73bc41d17ba366c1df4e758b4639ce33284aa9ce30c3c3e04e6f8a3a39b639e86e69cd7095c5dd4e69839e327262cc29718b1345e10e8d169bdf1a2c6f74c6598ca325a733c5810b493996332865f099d398e2f685eb1cc316042d44e5f8aee166a72ec18714ad396e36e81049cb30c3c14d8c509bcf062c6f34d478016000c6a34e5788ea125a552c1211455048e0928123023a2a922edc7530f0e176a72ac24700a532d636187511969394e61f810a8e73047439c46ab8d5607d2728c6650cd2076a137c275069a09ba651cca30ec9393e01780509c9b021404186a50c51392e2108e4987261002281c50302c9391e27b81489c8b062c05f810c9c871224720c3a10cd538fe14b81fa9c7b00d41e04e3b8322043269cc3f11a7138e61958329110d38de1dd85a89c6b11242fb83a1080538462708e1091db05041f2850c90d31efc427c7a30be1207e39a877f09f51df63d1877c90032b3c21447e99002207c3f480d510d1207e06880d7103d2006400884f01a623b23bbc4fb0eee05ca70fc0571c3d38ce23f8e318d1619aa717c5790b3538b63458e2b890e))) (q (q (ReplayFast.packedGroup 6 0x161c335483d87d220f2396c6890e593b6e2e68ec5889a0f6a74bc6931ec51e3626b878c9ceb1a0474b4e3d80ae27aa712c1df17fd355e0ef859e92070e4c2034901835a15720b9c1731309213e16182488fd308241b383148f53077c427417597fa38ba0b9c17502e61fa40b983e50f523e0478f886912011ea60b989031f020f947a487a91de9240e1a789029997039c2784c378d12309e2c6866a920730dc4814bb78062029c03449878a36145c4d849038ce205cc604869107ca3e044df89d7139221cc28b81ad0f221f2470987db182e13543d68c27176e248c2398e2513651fa61a787e891e7039c73a47e9869a1fa42b788f30112261a427c7bd0ebb1c8c3cb82fd1206167a37bc481199505ce0b98f6f02e605d4240850b02823b141f283b509561774066875d10a224141a6857b1c7a23fc772884f0ded1d760ba8173069a19c41da85dd1d8a1a441f2875d076a12042558e3d0ce2033428581410d220f946ab8e859aea3b926abc6710bba1a446ab8e849da3178c2d54e859c42272a73ec5870b4938f6230856f02fa10b22eec5810bba168a1e3c1af0fd505ce0ba84811d8a1c942858159078e0d340b98c3787ca1ea63388868878f05d4762834d09021c94285815902e619c434883e5118a0f1c3d484610ad6139c79247a99d8a21cc33884810a16050434889c90f9e1f240d686f90f123b9406680d1094e1ea426a8e130a32275c3048e2113a50f1e4398141186e265471e89c882e7050434883e51e3e22b44808e7d02e615e4230856f078e15aa0b9c85112023c7c34888ff0f7a1f3c79f81ad0f2e1be40b88173019a09f425583a51ba539f64288141186e23a447f8e3d80ae1f3c37c8aee9aff1a1c33543c789ce070405880a50c7e10b42e783a5078d332e2528d9b072638f261bc987080600640098ed109ce332a4c3c085087a24262b78e7d0ad5240e1d280cd09551ea641b84e31365194e3d487a10b6105d63298175135116767108c371bc105d648481750ca63b6a0bac1751f02261c0ba8d7f0fd2242448186710d22194c1f287bf069a1e642ce88bc9aff194c48481750ce21a4460483e5134226b44d18517107a1f3c3e489a70efe2f045db8c270f5a267c2398f5312352f561748348930f194c4d249098ca623ba41ece21186e3c22329c1751f0205d432986091e9220f4483866f13aa276449389c30aee19f434984771d0921e623b884988ea26ba41ec83d02ea3e0241ec8e71092194e3298d7f130e05d43f4883d0fd2270c23b868f0cde241c43b856f03761f3c2b5883b0ede135406a8498907b242443c856f037620f24c3cd7f02ea0f944c389c3139a1a3c5ea4d7f82ea35fc3f4834d1f051fa621e87e89f0715bc22488f3881223cc5674d7f82ea3e046bf4f6388ee2aa2780c2071ec535fe32981751e0235fa7b4c2f90f713c463de879705f2124c3dc4f0187ca19bc4348f829aff0d3c43e4bd58cde2f52329c1751f02194a3f4c4610809194e3f48175069a239406b89870d1e19bc1f288c913aa270c32984770f7a3c444cc876d139a35fc24c48e187523c2a3f4c1751f023da41a687e901ae1a44337817507ca238478084610ad613547c287bd0f2e167445c4f858d2219bc6fb89be9e031a4433783e50f92305c4ba8f0112e13e0e348866f13922f544df48e191c2275a7b4c1751207112420248fd81a6201247bcdfb1e7923ce0098cd68fd31fa4470c3e51ed11fa6348866f02ea0f9447087bd0f921db460b8f8102ce23dc48184771e0213e447e851b08c223cc2b584d509ca1fa424c4f818742112420448e1880e0e844704f7f897229c2329c0d70ca53d5e3c387529eab035c7ab8dd29de73d543cd4edf802231f220cc691083105d60ba8edf1db63bca7bec15906da142c7bbc6610d4d3bce4778edf82ea3bcc76f89069de73bcc7a4860907ca1a4433787bf0f460c842f8857b12493bce30483e50d2219bc3df87a30be215ec4824edf9e923bca2cec1df0b393b5e165863e9ae716ac2d283b91ae505d60ba89609bf70a8c31f44178bc618fa16cc1af0ac105d61a7886302ea37ec230856f0ad60b640b383f11dbe3df427781b7034a135476b80d70642105c7bb89269efb36a4272815903813b7e04180b11dbe18fa7bdc2e91ef31a2418d4f77811a0d9c15683149bf73b5c16c898b12ea035c1908f7709aa3b8448a82e91bf53dde0d684170f1a249c4db82e91eed105e33786910d2e1f3c37d876f02e2105c24c4ed785b2241c76b866f07ca1efc3d18e211e9624127bbcf771bf7121c712868b1bf636927bbc4e9090e38b43458dfa9e9b021c0e04aa98cde2aa216cc2d90e330d3c431459d8af2374c2ce83a50b9e10b431f8055056217c438c828485b30b644c24f139e260bf232ac68b09990b66348834d02ea195406b866f1e9a3ddc3de87231172077c17e82d912293dde7a68ef49eeb11842b74f4d87ca3da406b86910cde0fc41f287bd0d2e1efc3b686fb0f460c9c71088a313a63d342f082070d12118431f8ec31bbe15ba7a6c9c91b623b947a689b29aff11846bf4f7388c215aa7b6c2cb0586023279dc1ad15de09ec1c34edb9e923cea329c0570ca521267a483e51ed23bd232acf6d11c905d60ba89a91ede05d4477867107ca21a44d24175869e05d443b834f02ea19bc1f286910caa3d2c3aecf7110e9) (ReplayFast.packedGroup 6 0x1c3681585e31b1e0d3c386903b058641cc3144a118b0a0ecc2d1470d9a3240ac2f18f37184615146c783a1069e0dd473e903b058608543868fcb130e2842828c151019534667a58d189ea7261c4c54eef85b63bba5c8c82d17220e145a04d19a056178c68c8f17a0c216aa6c7cd532055346681585e31b1e3b44019802f006a169412782530cbe160c14f82b105963c5c1a7905f1a3213bc828845f17ce3d4c04650519e361a3c7768629089e15bc0d289330f220d7c3a083869e2f40ac2f18e7d1da200bc129824f053e08542d285830cce00d4019800f1b1e0d3c828813b1e2d4146279905109d141de1dd8ed0a0eb3c7418a5073a0560b0c2f1808906f241c62d2906f8cce197c18c506d8b0e41ae0ff81daa0d301341274a119fd628443e9506799a2093a832c20306f1418e2e3866aa0bb144c2b64d1985860b2c2f1905d036a34640de5061877e16142d2505f837600bc01a81349a33117c68c505d8ae615b46668180900f0d7c403505b840618a282cc1a106f141466c18fe502693c5e3148e3520a2142478b50578d12173282ac481090a0592829c6671fc7197c18d4f1781123c5c7f14ff585da05924c3c9871fea26f280cd019003541462278628a067161c819504f85d23a9a7d4c68b1f51413607381bb09ce15b40c08503094d412e54489b6a0930b8c6e1504784ae0a02822c5251b5116761f4859c92831a4c34a8940a0870ecc24184aa9ebf193c60f4efd8d0e3bf25acc323115d2a662d480351ebe3d7254ac6650cbe134a547ca8f17022a6413e8b62951f2a3c13c827f15292a3e547827b16b141061af8334a07f3ff4718503d88821532469c35b11a53f7e0a88fde9c63121c718503ba00211aa81cd00d05420b3281bc19d02c940d61c9801a87430e842035033802200647ae40bb8176041a818c2a704e940be1cf8400a05b19942d44fc981023f22776c6711dd940ae1a99014a0533a9c6c19027855608427c4cf890a1d40961578628a047112c1ee50218972379a80fc94d06b624aa80ec2e31c61406624781512032406e354850ea033142c0a8801a90932f1442489a0a02f05342855015912a0c9c473446b88d618fa809c6891ffa19aa386c92b13be26744e383e90e1940461c8801aa01f0d7c49c500d810602041bc500b86be37b2804c961019a35ee3378d7aa00f1a2c77e41d98b0617fc0ec90058bfe181c1364c319862113c0cf81510a95400e17282e700353ff61758ffca003020c04286289fff14c42b7446b888611aa7fec2ed00353fee220846a9ff30ab41084c31889e30c404386288d431a6c350867506be251a7fbc2ad04293fd628c89ae9f273e4c4b041b38296036c0d981809fe71a2c24582ed0cd503865df801b01c2129a7f8c655099612241ee4fd58642243a7c5c669062d2dee3388b7a97270c8448a4b4391f2146c47a482d86fe0e0459c482786b62042412c825105a146c413482b906214544154b3b96760dfc1c28b4296772e4c1c08b3a81f300d41df80f905c631d271ccfd51c723e2a7f7cfef06460c943f94fef90120cac4454df39be6246a7f6c899064e23ba7f5c36106be243a7f4c14d0a1d3f9e06180c50cd53c5e0428089038d06e60dc8f169fcb06641bc4fe382ca0602754cea913113f861af8de09fbf123c2854f538a62134a443cf53110d3f7624684029fb7258440d84d912cd2b3e4d5883f09b226e21f7c429159e0fbc5fc4fd988ee3f327ebc66109493f5671c88029e373c6c4864fd38af217c27e8c44901193f3e1d489528cff15e433f4fcd9f461f227e5c6770cf224727e4c0850a9d3f1e1d4894e978b11dc23c899e8b6317442d8445b88c6116c046477d8efa2f123d4c66d0f513cfe3488f3e9f8b19942418eda9f870ca44194f858d0e19ac74ac58b1d293d9661b801a9ec70ebc2554f379ec63e12185c4891b850c163c88741070e0c1418587b89e6b3cdc47c45b18cda1e443e48f350f621e2431882790b61383633686911ec937ce19288208c8b19146f947af9c1a1eba7e0c07f0f0a14723bcc67708f2146c3bc8c1e9b5b36b460f4fbf88a615827dec6771891209628b851910493eee19488308fbf1f7c2d8c5790be505d6348817483df15ec33e81ef0b610fc629e83f10a193ee62248e4108113ede3be85f0892300642484f659eca1ef233fc67f0f713ed669283e29f6719b479a4fb1899a133c225854a9f5f02142a64fad8d221f3a16cc66f09ba0b627d5c4891e5d0dde1f283768c670ae43194405888e10127d4c4890cd53e9e21e84049f4b0e043e94dff857237fa7d1cc1709f53e8628c8f089f3f0fa471049658cea25927cec2b90c613e6e347869113bd1d1e3c887db0d411aa62238402875b1aa43a383ac8b4f16042d34f9988ee13ea7cbc01100320efa126c02f049937062c08dc09bf311dc6fc4f939f26206a7cac5870b513e4e26e89749f2326f423b89a29f1f239c7c6c32910353d4e1908f529f170c9c3f94f89888e1532770c9751dc22582743c9751dc22084743899e9f0f15ec2f94f8590060c944684ccb894a332c2554f8389e212927c0c47f1e5d2ea60248134967f2cfc5d4855916852cfe2aa8553167d2e9e5a08ba70aae2eaa7b7c2ef05e2006a7b1c321065220224e1c6930d22270a7a9c32711153c9e793842a9e7f1f2460b8bc49e4b0e4c2014ef585de)) (q (ReplayFast.packedGroup 6 0x2926017804e91fb0e4c1e1485380120f32422c84516aa08fc51e4845846608d452447f1836e15b23f6c7ed11fa214a3f2c7f10fc91dee23b877b09f11fc60d781a710891f963f881ad0fc9440e063815c8dff00940b586fe926b1a3c34a893492cb19dc4b2510197460e045a34d7f88fe35fa2b0c6910ac142fe02b80d702ed3ede23b80d30931364612b8d9082df05bc85f4ebf87d23edc27c48698cda21a2543c35f0fad28965e98bba94472a1c0b68b009443288c75f8a2104f2289275fc27b04fa290265ec6631d7d292e52e859914cd28fe23f84e1099d06c60b581b08f8b1f1465e8e469447288c51f827f149543fe2438510a1fb36945f08428a1f7081c16385e1049539ce1da8e731b0d309e3408c26a1f3005c24690ad8a1e42b428450f7848204d287ac1cb043a07da879c42315e543c610a8248a1df15dc6fe50ed836e14c42b650eb81ae218a415c467105543a643580d510a120d6161820304a120ae0df8572904b2094415883486c719e434783630fad439e7f3801aa1cb0dac78050e38902129c870c50f21bf3a642844ce78022339a86ec03100e1436e1da84a482f705ec00d41bd889e06f22a1c6830a861a9a817c487205d28ae0c5818514553c8e24082e902b63c8a86cc47f21af1a2c26740a38056028a86ace0909c2434e01a84a49c0f11e470350d18c72351a867c46108490c1e18381f88e271c4c4204eb9936a20e426c89a683f30a6c0fc4c5d83f2317475c4f8b8cc23e2a3eac5af05361f52866c0910081432e30f8623089e1a9a864c2a904e9431e21f83e096f32de411d823504522d425bcd0c7043608b45bc50c796ca08845aa50c5840e092a2fac6910be9430e2b580b30ad943063378790a17f29bc555816b156142ce01090b2949f08f40224a2d804200fa094c119024a04a45174127945a049c08b8aec945b28b408d8a4e9a7f088c69f50bd817e041a85dc1d704d942e60ce83451a5942de2238e48a16b075c60750b3845e00f2792c081011211b221ec43d1e493ef67de898aa1630574855c00f215542be1708334a15b067c0ae50ab802e0f0238aca6514ae296452f871514c142a60e581f4974f02bc0294b3f967e2e9a853c1d1054a083a852c0ad053e0b4a851c0ab038d4286222839907c5417e2d7905f079d2c6e58d83cf0016327284fc3930d5142362c0908ca13b14a4285509b855a084a796c5271e5a142284cc5150ab9425684a8ffd1d4d425e2188454a12b162c1ec85cca12739f42d585a506020e5c01a80dd0035424633486630999423e1f28424a11b177c2d2508b87fe1422389cde10e263b52844cbd3066934de29c8d369d7b0a4c75e5087832e0572006c38d00520032842c5bd0a913a362068e8c9a430c3469040bb832612d405d508388763412364c0af03421b22840c2a5011941fe21b838f079933960c98ce49ff702bc2b18ffa9db317ec76c507d815210f420f806b0026100283dc099008141e6048801f18ad321e0a28c86a0e70b6c19a5069897232d2830c5c91ff11ad60e586b51d392b4e0c68ad28eb70c343ad46438bf6190a4a0c68f12813c7e3388f1e9bab00646ea505f846a176a699c2a31a65319604b8c64a0a30c1c74e4d3f8e161b0c01e800303e932d608b8cb518021f0c00480011a7d40ee3368790a0571a546bd46518cda194280cc52f0add3ffe01a8c0b01e93f2e0d381d89f6300d41df4b4d881a2d3279ec0490119392e0598c709b1f06fc2ee4d6389ce129a60ec6950f21189615c83868bbb18346b141d988ee034c24c8c1d185106f61518ddc836714a42b7417f806600d40c040e18106021431240db86a60d54070902b0bc6036c0d983b502fd06ce2308dfb0bba168c21285831e7905fe81585e301c2036c230863f059606f441e8e7d0762006c0d9817f09dd06ce2f1863f059637ec1a781bb0ade2fdc22781b30a56392c0ec8f4b0c5106f62b58573036a2fda0bfc4610c7e0b2c6fd81bd0a5a11242b7817f085106f60de8fff011930c678e8318952b2a5404182c3009a094a5e3c4cf2046133254ac21520d20b2c12548f38d122f1a0bdcffd200d036e06d8f8e82971a2c79b40db81c240ac2f180db076a23ca06dd02b01c220f42f18e7d1862168c33286670b0a3ec481585e31862168c2c286670cca39f46c780e1107a006c06d80cb01b640ac2f185a30b0a3c9c0a5817b152a13a409c4a958b0a197c33285dd2076109422e8be10a962a52618d02b01c220f42f18e7d07623f2c332866718623ec600d80db20a130c67e586670cca03841d8834f2056178c6c78d7301b63ec4065865f0cce40642c0865f0cce0dd44c58feb20be261c7dc8c3109d22eaa82fc5811a2a197c332903b18622a5281dcc0917f2134a7d8c0db0cbe199c33284d51dc23ec40a580caa0330c6c18c82031e393f2e8158d198bc616925a1c6550cd2360a483c6610cc6032a41ec3b91da11c363758c4f1c89038681585e31cfa346483b8a110e1a20f400d80e11fbe14ac2b1863f05962fda41ed02b0e1a178c73e8d1920ee284480c8f371e363f2c41e85811db520f61a785e31aa240ec5a188f9120a241c41e88e8a07719c4194880f201620e280cc4e701c13f2e386902b0bc639f468c907714221384070470da056178c68c8a1120ee39f46c790191e961c3276dc689040e3b6a051c0a300d9) (ReplayFast.packedGroup 6 0x45c6748a5f0ece10c42198e4d14d629a410882152142085c18184af007a30fc8864767811e02b450f80b114b633a452f8117030e008404280830ece29a478a8211042a085c181803d0f9a1af414c86dd14ca042c1888313095e3ed23b3c0b114b602b450f8117030e02d4536808f010a020465a84b9145a12bc53886c70d821d9c73b8a6519c61a943158caf0a993c5600c808507b939362188433086a29ac5348a71098a4282674c187052e1ce264ac11714ad09661488279192a096260dc2ab002a031c60d866b200e1a1c10a4c1b8172005c00a819d095e0aac32f85c1042a0c0c60d81090dce1d5468a8a691df633dc72685f720fe29aa60dca570242046408e8a6f14b6287c64780ab19b2134a37ec74b0dba1bf41818a57023a042a37ecbc3177229a42d683d28bfb0c0c7228a5682cb0d1428181a10896371c047816514c602b450f85fd0da31ce452f45fd979e0b148538df10d120c442e1866a82cb0d14281844b0342371c3688a6b17f6141478a84c702ca17f460d46d1a23a0d14281844b0342371c04782a708621b6c37e86d114de33a425f8a671ba20f6c1c683eb00323b8e2f782748da30d1408d86d102ce378c7718db5001e005c891c589202544766d290231b6e29ac00b8a6f1bc6046c0b386d0a2171c2c600830d0215428e00381f4a0bf16f46de83dc9eff02b40464f578606449c52b4ea186d63a361c08a649d170d348644e778532317a6dcc07b086610c421a8a6914d629c485081bd223a298a65cc293052e298c65c8a609adf110c35285630a9935061c08a5a9a0b42cc52e4c8f826615940cd90a296ab445c72e8d3114ce02b4123809f071e10c468283cf0e9e1d9462f8b55051e323a682c45107ca34c42138dd1015a091c2d6804f11222974008821b1d16297a628c6990a45176e14980a1089e11245388a6b222610cc2ed874f223e317a441ca63014208bc010804111031af43a5844f089229c4429ca6b0bb241fa3c3c2370042352225eca5d1b72004400c81d503a612f40e88085015602bc0568a63051a0744530827914de29b452d855900320f6c1ee84c50b7a15c45398231110512f625e83db010a013a3c1c04f0eeb02ac056870fa22e296a1c4ccf71efd01ce1168072842710ec8918a7080e71c3c52f812100e6084c147807d05220a545308a6503a241fc1e98a6b0b5a17ec2248215204a0dac55740738ea21d5460086c7221604240858a5b000201cc0c88193007a29945388a1f015633da109c70f14be04841098a1f013242cc35e86dd0212042c004807b0799084e0908389086602846288a5b042612cc539438994da0e2421d8a71055a448c3b1438989aa3414533802f20fe0f3453583891ced1c3e0908293061a072c75a8ea10e161c3c600875510a604223a4c21314be02ac7478a4914de299c149822114ba0c3409081cb1d6a3a8438787551a09084e15880ab07920ab42dd82451be208441098e8f14c20bac52e828d14de09e452b822d096e22042658cf71b05176e83f84eb8bb6295c25784b7097229bc538813319a215943c18d9909d5176e2278a710bb312e452b4029871610cc26f859914c6028431685db0b5e297c1568029079a17642248a6b16aa35bc74645d98156023452b819b1efd00a62cc802907161d343a48e8d14d61d5436387530f0e2fac50f84df0892298c31687750bb12fae04d80408eeb16bc52f82ad0eaa1b1c3a784330142350450f80ab011a060c0cc8c5f0ee70a5453245db9eae0f3a26fc4b314de3344533838b026602ac2198a5d149608d482f8a5f0482012c0088ff90b5a176c1e744b3815610cc896838f14d612cc22491310b5e0f2c52f82ad011a295c0c1819b033229c4532855317d6298c3b986e702421dd426f5131886644ac1e9512f846a2972896c43309660f34895c4b714ad12ce05584330ea21d4c3a78c0118761d94259877314c644ac22c477381560a8c0de8ddf011a29c4532819714ae37141848ce489671d443b9844f14e212cc2a984df0242295a22cc0a10c5a1162895c55314e2066c046828f05520ab45308a5f039e16bc11281f4a25329bc6688a669eaf3d5c2ec4edf84823b7c02751278232311221ec41d087944960578cf6a24710cc3648a6c86f70c0c1bd512194e2447e0c98a56a23b112c0cd911b011a02ac50f85c914be1d6e3ad8a56a2370abc3b1c37f14c90976205825d14ca11560c88a5684bb111c039807903061a94671902506f218ac2f785fb065e1154530825d0ec544661178a5ca22f0e14531511584362972889c38514b5443e19d8355181d330e66184d2a03f129c61080fc98f70b2c31f80af04a524f6348893c8987130c2e482ad089a36941ee8019073a08542ff83710c512a9640e832911d107262ab81c8898717246d2910e897b130c25e866a898b13142638c2a904f209c403480b84a6084a403c807101528ee5528a3b023a2b5a552c12b154929ee7f5901e94ef322463d8e449047208c13e827914f5208e53b827b15b51fb63f68822a2233ff46c1510fa21e17246ec493d8d261a5449e4ac1a2222b042088a6ca223104c2068a6a9947026c6518b54a21f1724156844d0a8618a42ff866703aa360c10a510d822e042a752cea513a5442e0c384b70215442600983dca20f1b7c3828c88a20b00c407d5097806a03ea5aac40d212d)))) (q (q (q (ReplayFast.packedGroup 6 0x67c84085470aca02da275c0210b761144226854909d6299c2f78beb0d7a1c443a2825b14c2351c5358ac108620e341f544eb855a113431144df848a417a25ec4b314c609047fc80110f0512ce00e911283cf007452d809f0232079c2d685af14e62d5453584b3015a445a259c449055e33dc0468a71033a12e452c8ca11bce298414990d114c5079e0e5801d14b604640c381f70e16300408583850972298c53880ad19ed07960f2811f14ca007452d8119030e079c52f84570e16300408584b9224a29c222bc1cb1d6a07dc14782930b5e298c53982cd848e32620f3c01d14b604640f382c98482445a0f3c2ab015e007452d818717ca013c3648a67002229c41c58211097216b40f341e5823e299400e8a5b0232061c10b8235043608b45398a5f14c634c415580ad1dbe013c5338213060600441c582110b5a079453686c914e212e40f3ce81021507966988a6707160c0c1558213015a007452d8119030e2d5453583cf0ea2300408581050972371485282cd14e2067c22382c882430c240e5821b053630d40f9411f803a3502039c30914ad00a625b8072803b001c00e8121000e00a4532811f14ae0c24444411f89d629cc7478a6f023e29a42598a6d17ca299c003802914ca0c0c52e8a57032212dc85480730dce298c3aa829f21063514538412189d644bc539411f800e047c25e9060823f001c00ec02914ca09046a4400789d629cc52f84df042e047c5378cd1191e29c40038a691a56115c5308013003a297452581cf1a2a16b462c8a570e0e1c0c0f2827914c60c340f3400794ae297c26f821709d629cc2d7811f14de3344533838b191e29c421d83cf0ea630ec3a88c01061a07dc0038ce4823f137c10b8a5f09d629cc055811f14ce15a45368443024229a41c586bf14c238a41548a651a8a29c452b843b061e1f5235fc56914da110c26f82170d7e0a8c3b18a628d7f297c0e7829704aa110c7258d450d7d15a626f821714be13ac53980ab096629a42268d2b14c20a5c0e78569011a066c35fc199032e295c5388a6514b21c5425a830f0d7e1c242f785ad0d3218a22b4c2af05463524532412194ae13ac539811f015615a40268a4b002634542d38121102d15a652f8d2b14c2113426f8217021e1d8c5318cad054629640cb8f7e823f297c2758a7314ae0c3408f8a6d096629a4226876314c624542b48314823f13ac5398a5f14ae0c3408f8a690b5e12dc4c0891512ce32f4753411f88861b5c52b84df021e00bc26a821714be34ac5f38e9314c216b4257876318b2442c5318183023e331a36bc02f0dad137e52f84df14c61d24534844d0ec702ac3b18a77a23602323a4c4eb14e608947478a6f052612cc2d78a6d17ca299c52b84b7061a317226fc0ab09be04cc02944df94be29bc2758a73037a29c415180ab14ae12d41698c150c7609dc53684df14d211346958ddf1efe29845328197039e0c3c53b8a5889d702ac3a48a69174e29942758a63048e2f6e1518c8c8e9302ac3a48a5f048a417c009804e8e9330fc5328e4d187e29940f4911514ae0c54187888889d739342758748974f00a452f8ba7048e298c67484430bb629b25d3c4eb01562e9c53187498e92295a5d3c2af191900a60558bdb009e0aac0cc80ab042e091452e8a73174e0234534844314da00a4259912897b70aac0cc802f14ba299c5ed8217048a29cc5d38a690052392c5364bdb80220aac1088bdb0b7629ca5edc2ab002208440178a5d0b9e292c11a85a711252e9e05581990556336248bccf1021515a62268dde83cf04cc6688e5514e6169c0f38a650332377c2b48a6d09be113453441e799a204cc72a8a731496297411a8a67015a0d645d38a6903ce115c02984af002609045fd8bdb062a109c5608916974f04cc72a8a7319a2299c21d838b09be29b43ea8ba70482297a0f3ce5514e6297411a80ad03ce014c372824118763a7452f511d9b4a29aa886cd2507b9079e0c8810b1c76046408e800114b6287c668811d143e046452d80ab021e014c10b8a5d06fe298c120824714be29cc14d8a4b0652079a854c4b70242042a3b1c1990ec534ae22680ab1c520aa4532808d0536066c0cb8a5714e229641878dc51a561b9461d8f159d6a2972695ce451a5612bc537845700263b12726c2471a930dfc5314ce98156336e0cc82af011930fe055819919b528b62d78cdb14d121fe1c18a5a8e3f073c18786bf83f61b8c722411f8b5a12bc52f81cf14de047c52b42a594ae16b425781cf14de047e08f82af14c9047e147808303220c3c0fd870b1802042c08f810f009a287a10ec5ad051e00bc50f8a5d1b9e026c51686bd18861afc53082a514be087485446bf94ba16b412a81f514be0a7c1028a63051a09e4117887e8463172453485bb14e6023c042808101061afc50f80af01563dfc5368a5b14c610cc316829104f208c472e871e8d7f07342e48a690b7629cc2d6808f010a008411b80411a921af435f86c514d61c4461f87030e42298c148827904b6079415e85ef149618b41c98a6d083a100a61fc0b514da30fc2198caf8b9229a261fc0b114b602d453686dd0e9600842d685c914d232fc3dd8009187e01e414c8a6514ae045c25c810514e20c0c66a4c3f8f9a295a0fac1cd052e08740fa4c3d987a01023b3c0ad143e00840588a5b016a29b40478083030e) (ReplayFast.packedGroup 6 0x1c004875705360a5452f8a630736287c1f08df1042e29742138cb108af0e040588a5a884f11342758a6887c316b42e487bb14d10e6e0e882411be216ec2d3431d813600fa166c22320f5087e226800703d907e61518c7083e3001c0f88a5f053e2fd20f8c1f1143e16b404d8ce314ca0a6c52b81910e7107c6003801d14b62d54535844703db0a8c7bf41e7896618e45314165815e110400384b314c60a8c046405380a6059453980130dc2278a0b2c053073229ac1c88a670026112c00e8a5b000e059453684271582026c218881303ce36dc72e85ad03da02b46588f7f196e013c52f828f14c2085c73441ed94c608ec1bf889114ca012467b41e794da007452d8a6f0ab215cc4a8416580a60e441cc8165015e004c026801d027105962158ffa80a7408c029809d8b92297a029d02300a616e4539405383ce014c536844b003a296c003809d02ca0a3c1498f7f14c5059681185ad08960f6c2578a57030e074c532809b1cd2379c530816514b1079e00e8a5b08960f6c52b8187095e408c2d6807d1d2229cc04e830d122d074e1878e9f03f1027610f8a5c80a7007452d844b07b6295c0c384af204616b400380af224a2994187808d02160aa43728a61187638fa021ce9114e5001e04e8a6d000e10d43ea4007813a29b404d8053000e296c0e98a6514ae04640ce8a590086297c1868cef0dca30ec52e81cb043607da0e9c0071a81027e02286bd0dba33ba003c09d14da026c0218a5f0306001c0cc8a1f14ae3c0c532409b8136027c1c44121803a296a029c5ad0242287c00e8a5b00a629a404e8a6d0086297c044808107ba0f846d2801307220e6c2578a6b084e01346e8810f14ae3964532819d034229642888a7109ee253a090c5ad00a629a40218a5f0306022409083dd0722299c0118227194904860218a5f053607c40f68a650f060f4418e405380a6295a08fc2270d55014e04e8a6d0866010c52f81830242296c04f811f097229c40d0819f14ca371414d830f18be312c633810f022e287c0218a5f0102014c52e82171d39047e08f8a65013a29b40908a5b0866027c65a8a1f0086297c52e821b061a079a08fc09d14da048452d8433013e32d408f4121813a29b4219804314be001c0cb819b0332287c52c8a7114ca026c25c87c6813b010c52f809d14e608a452b845703a6287c00e82cd013a29cc0218a5f01020c3409c8a5d039607dc09080130099115e166888914c6027453981d3143e010c52f8089010229740e58a57061a07dc22b85ad024229a400983e10c76332423742cd83a6287c00e8a5b0086297c3858c0114ae04646778a59033a3a3208fc11f143d04862d685af17c229a204ec1d3143e007452d804314be0b345318293013a0482166c087059904860e98a1f003a296c090811914ad04863648a7113ca0482364ca57033e29640d08a650086297c1878c8b0dc61b224f2c43b13ca29a2364c0431e2a297a090c18300fe300452b8a5d0086297c0c186c91b8a06740908a648d93010c52f81831a1d074e0218a5f0d9229940ce878314ae29640e98c0119dd074e3648a650f06066452d80970086074c52f49e58872279453541d38d86074a364c6c914ad27961cc8e908d931b240218a5f061e0a6c0c18a4b13ca296c04b87389497010c52f86e51876089c0218a5f061e210e74e8a5c8f070664164cc9514b5074e64b8a5c8087010c0e98a5b003a292a0e9c1d30f060494021c1d305921b744448a630482010c5328d4100e6279204cc09d01320e2652d801d143d010e16486dd0086060c0ce884314ae371453481070712372a444c38506fe296c0cc8a649087060c0ce81a114ae371473c8a708593074c35e88430592287a421c8891a3e2972021c843143e0c0c4448a5d0042010c35e86dd063a299418186dd1a8227960cb8a57188a296218ec199033a296c18e8a5693c70074387484383a60b2600e82c914b50f4660086c30089074e52b888903a60f444218893823a287a421ca57003a1fbe08c8a5a83a70204008804f14ae287c0e9889314ad074e08e888907a2296c0cc8a65032e29644448089010e278c4f281d303a229841a483310fde06e478788429127287c4448097022e0f4452e8021007a1af436e8e8d030606741c48dc5020d222644988891101292e3648a1e9127085c043820f002202040278880911322242dd820b14e6169c11d8a629113085c04080871b7522062b48a1e902f1b9c3aa878687a3021c10885bb20c229a452b83d109721f5653881a103363a3452d43d1810e083c52b8303042216b40c1810b0dce30043aa86c30faa287c021800507a11f5600e85a70e1d1e1e25c83d28f070b2450f4763804229723a4c30914c90c7618e8a588e8b0e0c532471599f2299a1c4c1d114c2297438a85c904620e24534471583a2298452e84af00320f7c53484b9096e29c4537844f19ee1a940d087671bd235bc05b47098522298c11887668daf1e1c52e46c9823a295a35fc0b5088632c22d3c0ad04820a7c108804f14e600bc2d3802f149629741208235112515a61198a5c89d700844408bea8053085c2288245048616ec50f8a6314ba00842758a6908662fac35e87110e961b743a2888314c60ab431185ef04b629845dc8d47060629ac1c7907f07da13d452b84af14c6287c08e8029097231145378a7114b2)) (q (ReplayFast.packedGroup 6 0xaac1e9800914c6041c107830305da032c247848b03ca10bc21d808d14e21a947e441e594ae062c03a80b918961ac408c8388820f0814536809d05560f4c52b818b000629a403a80b9000e16ec2218e4b14e6023452d81e5015e1af450f86dd0eae045c21d81070d4a29c2102c207013a0aac1e985ad14ae062c0018a6900ea10cc36d87550f0e33545384009802a014c536820518fa090452e8009143d081652b818b00ea027415583d3000629a40298a6d086601fc60080b9000e0c0c2fe8f571896339425b8a5b021e29c453780b10aca071a0a3c00314d2295c0c580b900ea318c25b8a6f097229c4625810f0da61ba41c1814714b6059c630410d800629a452b818b017201d463184b714de12e45388c4b021e1b4c3748d0902ce0e0c6308a5a813b29940018a69000e0ab404e842f086602345368dcd016a296c3a28a62813b000c15683d30b5a295c0c58a6900ea02e436c86db00fe1cec3aa8c0100e63394538844f079e0e3c535809d0d32041204ecad306ca298419785fb155d000e086809d14ae0c34001410d802e04341ee411b8c56338a086c0030606295c00a808b042a0c3452f40038006112c5388a57085e064c21f8a6d013602e403a8c4b021e0214007804d1125000e52b8075002e003c00383db07ba12bc2d6800314da043450f801d0b7202bc52d804f009a061c10b8205021e245c52f410d8236298c00b83db095e0f7452b80b90a4212fc5388193021a300408e80990b5a01d41f545218236298c04c801707ba16b41ed848b180e01d42668dcf0b4e30041f5c6c31a7e297c2de8a4f14e5046e0018a6d00a7001c01fc0b503f1000e00b83dd0b5a0f6c52b8075013617e453884bf14de014c50f85210b4e373c53186e518020fac61d86c314be00fc00181fa80a70074029811b14b5148600b83db0bf229c425f80750b4e1b946008dcf18761b0c29082cd14bd17e604d801707b612bc52b80750172064c21a8c628a4302646498a4f14ce421453943eb802a001c290829f1962331c1f58a6c859b088c166800303e5169e52b80b9095e12fc6e781088a43295c05c80170a420a7c150829d14be299453083db07ba12bc2d68e3b0dc638fa290ca5700ea02e4003808d1efe023c0588a1f14b6045c0c38c4a87d710c453585c90b4e14821f1c2ad0b9208541f18303095e3912115c6ed0e2e1bac63381cf061e322415a81f2824310bc05c8015089a113c2248a6914e229ac27b8e47071e0482112c007044a08ac5318f7f143d0f7e285840887a7001c047809b011a110c53643d19b9a02d438742318b86172c335412187da0cbc771407594ae0a3c0038231002a048403a82150c2602342dd8a730c02184410783df14d201e405c83d107a6287c08e8107800e39ec0838a71095e12dc2a68a6f0aca15621e9c01d048202bc0248a5b14c629b408c862d103104160038ce5020a043453884af096e153453785650fdd0f461478007046200540908075042a184c2dd86110b5a0f7c534807d002e003c3738755079e1e1c1e9838f071629c42578a6b14ce153c28085051b12399c1e041e594da373405a80af14b6298c50f8117149d01d61ef8a690462048403e80b9000e0c0c17680750b5a17043088613084e401c2478a570a9e29c440b8ce480eb0bb418183df14d208c42f7812100fa01e403a828f0172005c00780150422085c3578a6305220a545308a650bf217ec189866b14d6295c5df80c9071e29641e88a1f003a091452d8a5d1aa23d5c36f875903ca0f0c1f58dd114d90f4608e83d102091abe003824114ba287c00486bf14d9169e00b80151b9617242fb82ed0d5d0f7e09085a705da1b245328a57002e17241ef848b1836032a364c2ed0462048400b829914c217242fc86afa00e0f7a355c5c907b916e60578cc48b4f048400a8dca84df169c086423182420a3c05c801504621134227844914d229c4535826f042a0c0c52b84b919ca169e601907e84df08c42268a69089229ac1c7844f14e2048403e80b9002e003c2d683cf0e9a1ba4137832f1ede391c21380c914b109be118861b0b5a1124535844f14e21134534828f01720054003827514c20a64532837d0606350c52b423182420a3c00a8007011a09bc13a8a610522298c290823114b9148631182cb042109be1478007011a048400b800f002a3dbc1378427042a188c108862905960dac3b98a62884f1704831426f802e003c7b7832f02420a3c05c8015000e123c064848b14ae102452c8a6b04de16b42e48a6906921f146708a7086930d34606834884df0854314836b04de2f52090ca5f05360a5c5328a610676297c1498a63000e0a3c0908f7f143e0a6c5328ddf14b60f84536829714c201f403a8017002a09d42fc83731ae20bb480386a50c2229c41ef8a5720d229a2090ca5f05362994147800702420de414b8a6105360cec5324121889229ac2268a69071e113c53883e114da0a5c530829b14ca01f403c828f0172005434c861704ea0cbc1a28a5d14b2072c27b8e470dd61bbc357873d0042148450f855702410f860038443197100261568021042e026c01c8007084e010465886bd01620b2c162874b0dba296c0928a570ab200241f087670c4e29845e78ea11771156652d8007030e34d4082813514ca0c0c1b9834b1e6d0e6e0c886c1013639dc53086bd0e96) (ReplayFast.packedGroup 6 0x12cc028410788860234082c2af0e8904064f1803b14da007452d8007043e03fc5348b5514d503fe22481ec819329a452f8a5d0562176c4418a1e813b1124535844f14e20e3c04d842f03a22984148911f18be1d3c2ec83cc80ef113403a40399b6e00e45374075800e32c40588a5b024a297403a8bb900ed01d652e807514e6090c6f8807794c21d9c52b407594ae023c52e8237008a1af436e80b114b60c0c3b38c4514c229641c08df103a2299416282d4807300e426a812b0276206a039ca670046088c08d8ca32239014e2c185a88077014c228803b1b9a1c3a01dca630886001c53b400b8eb6287a004d10f1bc50016003800505463302002ca5b14c61d1452d8a1f0012297c2178007000a1a94005854d1d6600ec3108a6b086e29a425f8a6f026e366c7c9403b800e10bc352854d095e045c03b8dc50f8630043618d048017296c50f8117085e001c2b1845b1a9e29bc09b8ce30b92171c5348437096e2054535902f099d002603b807b00fa1ce2002c2ad055e297c7388a648007001c00b8a57000629a40048a59018e0324002842f087610dc2198a7114d629b42828409080217dc33586a317c6188452d845b055a0a8c1578a5f14c629940b28e71143d00160048a5914ae01d405c800700e629c401d8105089e02340028a6d1b9a33340578a5b14c6287c08b8e82800b04140398a71013a00ec52b80750172001452d818702310016080810500e629c404e803b000a297c0018a6914ae01d400e81bd143e298c659800b0ea61d5461d86c7059a03fc022400b800629a40028a5f00e629c40de8a630202007450f8ebd0b5a01d401d8105013a32cc227800914b2005c83f83cd14d6002c282825d080104060028a5f00e629c410b810114b600740de8a1f0446298a080c10500e629c404e803b000629a452b80750172003c0c38cb502023132082c1050076001452f8a5700ea02e41578a65032232aa082c09900a100ee0398a710076026404e80518546298a01dc00314d2295c25b8a6f095e01cc538814f14ae001452f830d007629940018a6914ae12dc53784af00e629c403a80b902421fbc625403b800629a452b800514be01d405c830f18be1b4c6258c67020a0f2c421810f000a297c05c800f042e07ac356803b00a1041603a8c5f18ce1d3c0028a5f0006041c5344005855a0012080c10f00a3014450f400580e629c40048a590192031c52b807501720054003809d000a109c2278215011a0c0c631819114ca1a9460d81471f9101fe08e8044800b295c0028101020601cc538809d0012296406480c7000629a403a80b9002a109c227821500fe300408286a5021b1a1418c400580e629c404e800914b203240638a5700ea02e400a8005143e007452d8187084e08541818c4a800b000c5348a57096e29bc257810d00e629c404e807501720054002814f830e064452d812114c9051e0ad83788243113c3528de8800b312c36d86d506061d5400282150b5a1eea086c07314e2027452b8075017200540038a6d1a8a110452d808d030e02bc50f81170ec61b5204ec007011e026c046844114d901ce0048a590192031c00a810d14be01cc155809d0606109c10a409d821a297c03982ab14ae064c0018a69097201d405c83d318c501ce003809d14ca000c53480b914ae01cc0c984b900ea318a086c10d14c6295c0c9800314d212e40048a5900ea02e400382a307a631346318121021e0c0c1878a5b14ca02c41b9814f038104860868a6305460f4c52b8193000629a425c807501720462086ca570326000c53484b900ea02e404c810d143e007452d811982323132086c09914ae01d40c987388013000c5348a5700ea062c0048a5f03ce298c09080990b5a043453884b90876408436d810f0eaa0f54005838b193a299c10b82231c9e287a086c10d14ca079c53181f9000e02640a3808d0012297c0018a6914ae1a940f284330426373450f8a5b06f61f020f2c10d14ca1a940f38a6303f2001c04c8147011a295c0c5814100ea02e400b800f0da61ba40f2830306fa0cbc7b78149019613d42458fc883cb079c531809903c904360f38a630012297c52b830f0219079e0048a5f14ae062c03a800705460f4c0a38f7f0e72287a0a3ca570316000c5348075085e112422786db14d629c43aa838f09720f32090ca570012297c1868a6303f2002452f800314d2295c003810d14ca04842178433042602346e68a1f0f82296a090ca63021a299404c8a570316000c53480750172001c63184af097212dc5388a6f089e33dc67186a51ade37a405b81e70c7d04360fc80990012297c52b818b000629a403a8015000e07ec36987c7021a051c3748759095e12e425b8a61065e29c4537812104ea17bc2fd8a6b071e0fb427a85470aca21fa0fdc00314d2295c003842f0866023453680af1b9a287c7388a5a83f302640048a5f0282241c52b818b000629a403a80b9002e001c04582af05522994530830f066208ac0868149087610dc21984f514e229ac53684090c32153c637848b18d1041e67d81fa8013001c004809d811e026c04c8a6d03f2298a004ca57031601d40a08009013a01fc6008907000629a405c8015055a085418182ed19ca29c422781050d4a0c6204ec00314d2001c21d843314e229b41568e4b19821c3a004c141000629a400a8007013a))) (q (q (ReplayFast.packedGroup 6 0x287c2e48bc306220c4c7da811d095e341437e86bc8003295c005808f003a287c01f807b00a2000401c8dcc800300fc00e8045001602dc0028a6b14b601045348a57143e010c52f80010d7a1b746218bfb1b4a12bc2d690a30f85001652b801d08720012000ca5b0086297c52b801d143e045c022800b016e298c01f804114d2023c01e80230002299c5f38e930b5a12bc69f8c010f85010e52e8a57003a287c08b804514c6010c005808f0106001c85986bd0e2201cc530838301322992039c043007e01045e18a6880a30114531801d2232287a022c03f00f6295c005808f003a287c05a8a6d007300e43684043807e0104534807b14ae002c04780850106007450f8303008a297c028843114d60e6403980b114b6045c6208225008501ce01f8303008a297c028843514e211440208a6900f6295c005808f003a287c53180b7044636e462084bf1b9d014652b800b003a287c5368dcd016a296c3e08a62808b002c01c83d114d900e60208a69003a287c21a8a710b9200e2020ca5700160074219843b14da3734002c00514e100fe00e8a1f0ad2295c00e8a1f023a014402286c50e421af43888a57032629c40c58a59007e010452f807314c6000c52e807700ea298203bc00b011e096c03b85ef0c5636fa04cc1cd04b10146028800a80eb0744004404194ae445452e81cb00821af4621830d03e5010652e801d143e008488a8040808b002c047801d008a287a039ca57001602c452d818700a3023c00e8d01143d00fe52b800b011e007450f8a6500a2298c0588a5b022e00fc52f830f1a2e297201fca57003a287c005805114c602c452d803f14ca29743e6801d143e2974010800b14ae02c452d8117016a29b40c8808f042e429c5308e770d820c72028c01d143e446400e8a1f0ec6295c5328191003a287c005808f185d008e00e8a1f0046002c047801d143e026401e8dcd059100fe01f8a648083002c0478040807f295c0c8801d143e0c0c01f86b114c500fe22b800a805302c409f400b80a229a4005802908964482014c01d143e00a452f800b14ae064453280071b8e298401f86bd1886348201fc073007629b40288a69003a287c01f802914be088c04c871480e7007450f803f0052297c111803b14da001c0288a6900ea29946e38a6100e616b462c8c430d7a0264533800b14ae064c53884bf011a0874152407380ea2994005803b14da0144534801d143e00fc0148a5f14ae064c538854900e502660118bea80a30264028400b807e00a452f801d001502661e4803f0052001c06480991d96298204cc029007e0f24064809914ca0abc003808c813300a452f81cf0866007450f803f0526088c04c845518be319c0f9830f14ad00a601482ab14ca01d61bf803e805300a4028c03b14d900a601f801d143e001c0148a73047a0234028844d14d202742278449042a29c45358303223e295c25c826f20fe0004082405194e632bc2d6842f003a287c01f862d0132001c227844914e229ac653874f0eaa1d9436384590f96293c2a88a5b021e071a014c5bb00a229a401f80070052084404e808c80530144534803f14ba007450f822f00422fac3628721013200a4315807700ea298203bc291023501d601f82b1003a287c0038883210101460038cd8807f007450f8a63007e29cc03a805114be16f403b4051803a287c1138a5d007629b4531807500a2007450f800701361af462181f514c2113465b409b803a287c0108bea80eb00ec5348a6d0866007450f809b00ea01440038cb114be03fc083811f14c1041e028801d143e0a74169821714ae29741868106823f0a5c08f40ff807e18e4539407594d200fc0288075042e297400e8a1f004200ec2278a6d14e2176465f4051807e29cc00e8a1f00a2297c07f821714ba00840928a69007618e46998a6d03e22fac53886bd0e96310c8288a65028e11244294147854616b400386230bde327c1438a60824b00fc53985ad024a29b46eb8be71b4a10aa092c44d003a287c07f8a5d0042014452f8217000e2fac35e8c4320a22994150808c81ff00fc03acbdb14e5014601f8a7304860a7c646403f803a287c00380510b5a44bc0928a5f00ea29740a38a69007e03fa0a3c01d00ee287a092c051000e16bc53482a319b1041e87a8021187904163aa86c717d50406615821081ff13ac5364051803a287c003803f054629b4046809b089a112453486d714d50076003801d0eea12cc53182a300a2182c046401d824a29a40808a73003a296c25e8a5f0b5e03fc0418085011e02b4057822514c629b414984331cba2c6a07fc12514d2040453984bd14be16bc00e8a5b000e041c0828a63007e0a8c07f8a6d011a29ac219844f071e29c41e78bed0f9504160928007020a023422180c914d9041600e810514b5041e0808a73003a296c003862b00a2298c316810714d9014602882a305a5049610f89e2823709e415e4119809e36f488440518966298c0038051013600fc53640518966298c52e824114be072c0568217020229cc00e8a5b000e01447bf842f023201e41f0829b052e29b45328a61043e03fc2278a2d14d229ac538838f0aae0f3c3a887530f0a30ec0fb83030bb2148c28e869909ee31dc52c4119820229cc00384b314c601447bf842f0482297c10b801d14b6087c2278a6914e216bc0c48b1a80a3) (ReplayFast.packedGroup 6 0x307c47f842f10a10f1e34783c71f8623fa1e3c7910f16384c48083c68dc3121c285834d06a2144c4998eed0d1e0d7c3a346c786aa0d343708e990a26050436a83510d8e21f44e8890d129a06b433886951c261f3c26a86f91b3605c44d646c7869a0d54370853b0a26050436a848706a21a3c37788d70da60c84193832909aa243c447880f03f61b1a377c35f0dda19043238c1f18fe4102376c35f0d1e1f243e98bd30c9e4102375c35906311b4e4a1885911ae06b436946e99ebe4102371cd7105191b8624386d906aa0d3471584d30dc21a6a2e3c5c706291b86881819d0b920c5236dcceb0f6d1b661a881ec8daf0d6c85741d38322074a36ac5391d5e1a0c35385d90ca51b4e3388e128da3440c609815c8d9306b470946c7a2061882362c85106521faa360c9cb1e12274235fc6670c411af6230863e8bb3121c29c85d90a1211242df8d968d7710bc3d646b39faa235a06ac6b310ae03543f346b381ae034440646b18642235a357c4870a72383a34dc231063519766b88aaf0629194e0ce822e8c9b3cf4124464984862abc146462da15642b2310c31b06324194080460b857e0b1404645fd8716380a2fcc9cf035a21ea2f8cf2d068917be71a85088bb70d447f645d9890e14e475786830d4e3cbc2e3c19d220516e677285b19aaa15fa2d7d0450a4a30622d3c1411b0115fe1af9072818f031c0b1456989c63b121c5c0df01d6006a0c2c1c50269024e0c28092816702cc1c5456387ea43e2003c0b5000d156627190d88aaf0a847f2411588923b6205dc1150175148623f90d489eb02a487940f9981603e2275c66f0d6512fe3388ef8897b0bb418d44b78d2216c2259c53f1ef911661758c3688af17fc2268eca836302945794093812606c222ac29f1bb9062e0c590bc889714145fc443d8cc23aea19ec33d190910ee34a8ef8886f03b470143778ab60ddc27c442f9b5624021d6c5770afe0eb21f6c10315f50fae10581da87c319bc6be43d58cde37da1e9c5750b350f462738c20879f080c1038622879b05147e643cb86fe1ed2082c66f02090af627382bc8793369c21e8d68873706ec2b7438f833a05821c5c44319b50e2666d8d10857b11fc15e84a486fb06dc6c7437b89ca132a1b9c06307dd0d961d4847501a6387a1a2d0c308da15aa0b8c0d702e104de2b98be5026d0cbe34384ce863b015c5e5828486231a1418d42d58cda19bc4ac42d39d160a32166c3f921c2123c07a80350062389a164c5ff0552189a0dec1bd0c7d098e131882314f10af65f4856a83df17540f742a584d6076a14ec2db05f9040618c831b0556040214dc145034e0d6c6148d55215d0a5e61486f321310a4e1f4877d0be10a4629c84871aed09fe02186651b1109ee26b8f4683e30d7c34f41eb83e207aa13cc433196909d62bb867b0cb909be1fc90e084c701544118ad904fe2b9212ec011002a03d212dc0831e990966052806e847b00cc67f42378d021a9a117ccdf0d4d08ae0cc81c501060dca114c2571f0d08960628f18843f14b42b8843f099508762f987330665084e17190491ec9083e86f8ae2840b35d4614415f8182057a0fdc687040e0c6c18a904f0cd2199c26684cf201a112c0d083d9011a404c15081f9808e09220facfeb125507ce1ad8bbb0d760e1a0f8c229108907b648a832111cd07ae42282270436291200ec58f003a075400d41e780320796154826c839f11fc2418eda838f0ba478241658c0e340a0a7c3a90b35051e1db84aa82530b8c0748300824b11fc6c690d9094a03ac06f83d91ffa39d2090c0cd1b15047e32686491af904761718d8309ca0d2c876837882370b8c753411786964032083c28d069a190c214410581a635f207fc017002603ca064c0c910ce034447540c981a60354426409f9196230c22988ba813b111c6ed400980122a6c5488279152d026e1748ff481331984334831880ff38842bd865280fb16242c185e480f7279c4f48f0e80f31834415808c80ef1af48664075825228ea039c5e32125014627884a6808b098c2ff404387f217fa020c01b177e3d8a01fc425007710ac01cc0a900d1008e349866f1fb100864c3869a803b199c32f83168017201c1b08826801300245c1827d16c9002613f827b16b5001e151863b05a100164bd8ea31311000e30f8627089217fa000ca5700721d240038a5f0046295c00e8a1f000a296c08b80010016023c041800314ba0084384803d14c21af40e886dd001237142ac4039803a00140058039007602da01cc00714be000452b800b007229843848a5c807300e4532800714be008c52b801d143e001452d81170016023c00181d1001229643b18c568073002c05a8a6d0046295c00e8a1f000a296c08b800100fa01e40478763007a1af41cd8e5a800f008c52b801d143e001452d8117000201e4005808f0106000c00383e105360a5c5368a6514c20c3462a8c3b007229641a28de302ce2974632835521ea155c13885ad14e20de43018ce28073295c0058023003a287c0028a5b022e023c04f4023803a2202002c00b003a287c0588a632232000400580b114c60a54532829114c20a4c52f807d00f2295c00e8a1f000a29a401186bd0dfa12bc89584b914de048453840238016007450f8a57011e01fa002c001052a29941488a610526297c03e807914ae002c0478085003a)) (q (ReplayFast.packedGroup 6 0x2f457640b18016139400687f10ada430c1a680b10996007c21f838881872e3c57480bd831e02f205fcb7115be02f627b84391cde062a05ccb8d16da2be40e69107031502c600584e5001a1fc4861810f0aa20f1c257837f1756063c57884cb031602a43738ba50e7a02ae27b84390a3902a66298399181218545f0405d89ee10e47e0400d8ace14b42978531001a002c272805c8127302c84b405d86aa0d4409c813d005a02bc07d80170186023403b834d06ea0d4402e888680ef1a2c61c911080bb0afc5c8400d80160f1c1aa8351069a139468d82bd0ace382474c853101be384423f810f095e04f45f28217001a2b4458281870126131c5f385ad00ba2c3c0e9830d163201dc48b40938ab20dd4013c381163100362728d1b1c120af47088567027a2f9427a853101be11fc087800d151629f4013855906ea0e0454e4027842e12bc2638be70b5a017454981d319e601dc54e400d89ca346c5f282171c122f7415e85670a62037c708847f021e15442578027098e2f9c2d6805d012607ec006409383161b946278c3b0e02024c59a830719e62d0403bc28f06f101766158231040e0bca013c4e5057a159c708810f0aa212bc2ac800d03161b9c62787550e02024c5a5907f169100361ba8af107022b5a005c00b1c120d541a8852101e6030c2fe80b90d320f1c013805d00ee003423f8d7f0b6a0cba006c56b0a5a346c2a4800c80ef0d541a883c70bfa002c704802704b602e434c852101e601742b5852d018611fc0de8627065e1714313405d97c61a6a013ce090a4203cc0618d1b08fe15cc00685c517cd00360a58a3e80170d34005853101721a64006801f855e0de2006c34d078e0d54005853102c214b41a880f701721a6432085fd095e09dc00685730382023c05580a501622c0c02e8aab154e2ae45138001004e007c55a830f0446391436e807680bb0d7c14c80d50ffd009e5558aa715722b145138001031a0a5400f8027158602a402e8ca908661b3455f8c4f098a0e641f140a98816104c7248abc804f103c218400d869a0f1c1aa816106a203dc5f1816f20fa0a2414584f501520234156800d004e2c145688b1916262c2458a8b0f0222086465d402782d202f456b8b4116962cbc59c8b45166a0e34013830f04321ad2006cab115760e0c55c400b86a20d5407b80b90c8217f41e384af069a171c2b5856d0d8e02240cc80c90226002c5788b03017e062c83e828909ea30045d28b8716ce2e840e6800c80170d342fe80b90b8e0d542b686c7011206641a883c70c8203245f8909109961a64005411397e2424426586991632002e005868b063e3ea435540c981ee03245688113155503262b686c7099606640c1856b01ee12bc0a4814501920d7c55d414985322aec55381ab017e05241b0870c8533034406988d483572b2455384f71586190c2688c0907ee41f455b90fd053216b42e4871f156902e632085fd0aa20f1c257835506a20d3427e80b90b8e15ac2b686c7030606642a190910356034434d80f715562aec5538ac9129a0d6c0a28e451cda147a0d5c8311022051458c8d83104d02e627e86410bfa0f1c257835506a20d34298852f02c21b4c2b986e10db2069c41881450172346c07b842f155502e60d58bdf09ea28d40b78a83003e00d407980b915a21f0c60086c3064e00f236cc6e10bfa1b4c1a683c706aa14c40b0852f09fa190436c8b048dc30d3429786e109f91b4e1e3834d0a5e0d5429884fd0c8217f40e080b10da61b861948810886310c402e46d38a6214bc12d837902c21b4c58c86d9828a3eea369cfbb028a14de1bf8b1489fb19042fe83c7095e0d541a8834d0a6e144c298852f0a5a058447d880511b2069c0ec814511e22c142908e0904b6159c0e080f3019a37741bc8b25011e02e414d8c2915a22c5458c86f1052a0d7460b8c63086213f229bc6410bfa0f1c1aa8351069a171c2b686c7034a06642a1909117e223ec40288d903b205144788b191c6614da363d0c3038215b234dc47f17d21292343cd2701661e5233cc1a520b917f61aa83510d8a17f41a884e1078e0d541a6867906521884410882f101e2e1416d81450ed22f4c82045fd89c20f1c1a8834d0c8219e434380d70d361a0c29786a706b20ca441785fd101d1a6e420894d1f96271a343c329104119e647788d711f23f2c401464186aa0d4436245fd970a0b6c0a290890ed1171e1aa90c31dd615b21e3c355069a0f1c8228525090e0d442fe84e51e6e38e43458d971c561a6c10385c68c43188487480d301a223ba310c8210fd6035c40145fd878e14946978487099a15ac265868707322f822d7c4e10b5e382229bc8d311b10f1e1e3868b0db110be06887ec878f0d341aa83c70daa262a1e3c4870d8e142c29d85370a262b8c1a683550daa0d4437083c709aa366c25283930c421b4c2fe842f18563fac79c86790c82234233cc1ad069a0dd428983510cf21f4c44389fd0c1604b412446d38da61bbe46b8329101d1b4e473835f0c831a3c33887468c4323fc19089211f8610be6cd8487094a00d41c98ffd207e14ec36a80df1d2a18821e3c6e10d1e121c285851315c60d341aa83510da60d7c2178641094a0e4c1e387910fa617f43c586790cea1bbc480892108b2272a377c85508b221d2320c4870a16144c1af842f09c60f1a217c6410ce2) (ReplayFast.packedGroup 6 0x88e2c78591071508660b98d68815702ac5f841f5805a439a0e9c1570a7636a20d5c0b508dd06664ba84db10350656230863f0852029c0c7419187523bcc0a7418f88523a24212418d88f20514149417584c2164483541718d0a14a4353416f8a263d3c20a414ba1b619946c340998cf6385a048c2ed0195002e0058110805717ac6a8400b80160f1c048802b069a02644a189bd028a0ca47ac88330d1637bc4d18f9101ae052c39887350eda1be43bf849b1aba352c1d2841100aa0f94215899282970514839857f06b20e044e886a71852144c7d186f081330f1c4b8834d013205144994099869a0f1c04881ad0132035c0b886f50eda1bc460b8bd30642052c1ac816f03ea05d45c28f9909aa144c5a14175927e16e44e3416f869a0f1c04881ad013205c43788c1717a6052c1ac86830d4e144c7cc8970829741cc4994099835a0f1c048867106a20d340a5816f134224e4349814506523d6c04c8ceb20e502661a68355078e208404c868b060624e410b84af06b20dfc1ae900f062a26b410185430d4e113c046808f058a01245808acd146602940858a7f180238020b7c091172602440158def1f19052e01583510bb638e46f78886807b0b1c6a9803c829306a426e81d88227051436b40d18cda3072064c66d02e902461a888e6807b0d542f18ed1082e39f4064402b86a200ac473402388ee051434a80231afa1554102402b801625d41e38971022206b401e8695005619c4102403d869a24ca015c67106aa0f1c0888351069a033406b80d1007a024416d869506a200ac7f68207062a0d6468940d18222002c06680d701a2044c0d68355078e0d441a68e03038620bc40781451e6e0bec04c8afe8227268c701883282230d5443140fb88fe116406a40f388a618d206ac47f1c06138c2ac838b07221292061c1990a8502660638161033a360a04ac3dd1b2d00ae79b8e031eb5002e1e3835506a20d34005802b0132030c04a80cd1c123bb426a80bf12820c8448688f910a2051436d40958132030c1a6800b09aa00ac05f83c706aa0d44190890d11f221440a287b70e6a1cdc37c87e3012a19e43d640c989ea0b4a061c099069a0d44358409986a200ac1a68355078e002c48784d5017e262c1af80c30a26234442a891f028a02642bf40c389aa15b40d280c3019a3824467885501ae3d6a061c8d11e6a21540a285b1185102fe341852f0d4e1e5405ec199045d02e63c0877f0e6e1f8437440998e6a1cdc3bf87e31e4213ea035c01f013100ae00584d500d600ac68d82bd0ab20e4429683dd00d600ac2ac800b09aa346c1c88e0901be148423f80b188b2006a048c1451342035c47c405d9a7a0a32015c34d00d6002c26a805d06aa0d4401580bd05da02c2015c34d00d6002c26a805d017214bc29681bf012202c43458669099e199c09d83551a160d34015808c81730d34035805d0016135484880b0812b23e4614885080d7002c26a835506a201ac05f852f1e3501ae1a88355078e002c03580950c4201ac1a88355078e002c04a84d50172144c05fc56d0d8e06645a140b981720ca441087eb105e051423b881f0afd025634584d508fe382406684cd0a26025405c8671065220bc3f581450dd902e640186c5034e23e41af814518521bc45e08bd30dd102567088f1a80d7002c26a834d06a21bbc05c835500ba025434580b10cd2199c1769091099e14bc296808d017a342c048813b005700ac0098399072201aa05ec139027a00b407d40b9837e15cc057813c8163360c75382ab0d0e0de204ac68b08fe14847048e111a36037c04a8e950d7d02567f98e3301e602547fe40aba046399204ac3910ab1009e0a28477103e42ba006c0d70ef5002e005805d09ca00342b585731a4e14b40df8027012a0244345813b015202ac2678099055610f2055c34d06aa00ac009839907220e74035c457084a013c32e806b057e0a32015c34d00ee00ac811820d062a155c37140a9837e023204ac1bf09ca148468d85590722023403bcffd00ed02461a6835506a202442ab83791ae20aac75382ed220a0a32048c35506a241bc18a8ff32102441422a828c807b216446b80d71271009e1e3835506a20d3479a80270d66051479c4027801613941a683c706aa01740b08cdf1632009c541828b0a6d009e00584e5069a017466f83c706aa058458c8b0906a200345928887042e3cd42b585130ae6043c2578095004a008c7ad8e09025a28d4568803d06120644729400d869a0f1c1aa800b00ba0584006809109ca009c0548cdf1a2229ec58c402789ca33f45828c83004d02a668584cb168610fc6ef4091801a0d341e38355001601740b084e5021e15442578b1501220c0c568837f070a2c6458281bf1a162ca4265909103263a9c054810b05562c84373837908721cf462840918016139402e800d069a0f1c1aa8161162a0dfc66f8b1880bb1394876400d819202c400584e5001a1fc4861810f0aa20f1c2578277099610fc05480bd050e0a2c06a828f057e0b04048805d17ca10ac1a2409181722e9202ec141032a030c05f81cd0156062c57e8a7d145e024402e40ab8dbe1b9c382873d191202ac5d540d589ca331426540c98162002c272800d0fe215b4861810f0aa20f1c257834d19be132c5f88655087e02a471485ff017a0a8469d863b17923c1a05ecb9d172e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1772052c60306a6029426a834712e102962308f730ae60fbc0528cd7031e004c5fc434786a60074431814508ee1f245548c17074a13fc1f290ce868302ec083846112660d441aa8347068225c21a3c46109aa066c2b98d271b1e3f6a1a0c47711ce218c0a280d7170a1da43b88c170df613ec61485131ac10cfe0a28fb71af242ba147ca89130909ae170821c820f25844b8893304d60b5400e897b020e26142bc87bf0f460a3c45c833384ae17ca147c01d0d2e1c9c3e7876f08ee0d4447383330b320a3c24d4333853a0a3e1aa857c84d725c408386110009041e16a80bb1266262400e87cf0df21efc35c8dff0c5e18c445c845105620d54083886300aa0d440a28d5d11cd064e76081dd056a04461f1879c8177254c4b8897b0176064c4c240bb8c06254c05d811112ae25744ac819387d221a2088c97105aa02ec088893303260b5400e87c90f1226141f48fd2832700744b5897908ee3cfc3df87c917b205143d18bd30a26217c199825706aa22d2088c00512f60ea40c9896f13060fa471140bb8c22254c4b081110bca00140a083bd0d3225ec1d48af703260ea44b7897f0176397a0c9c3a902dd02ee3cd876f0f26305c23b8d4b1b9213ec24d83e7096a064c05d86e70e7a148c6f2855108d22ec2134c015092105be00e8433130104464a986110222007419f8961131211dc1f282d5003a25ec1d487ab051e25cc3e78e97039a1d7c26a816e822304443088953003a0cfc2f28005077a0b544bd896107522e2c1348b1f0d4a2e8c198826a851f0074219411192a60444308801d067e18442f28005077a0b54147897b02ce0d0449788b3028a015c58f8b23150a103475b8b2686830ea458f814504d50a3e16a801d000a25ec147895f10ba256c45987bf0f323b540ef835311b90a3e1d48989003a10cc5ff88b710c2077c1a988e284d70a3c498411184aa0444135894f125a05145bd835111b509ae0888611003a0cfc12a835104d50cfe4b5895712de25b47e38432861f0ea4219426b85aa239c1358411125d09ae00e847701ae23844bd426997662eb427b8b1e803b00740b6c68f131500961fc80432172143200ec5b10c06009426a83990b06007425c851d0b723b8424386830a723ac43088da519ea43fc0228268804b180c30884b9061e111421883990b061474351834d00a6009402183b904d60cfc1974025897214f429f8619011a023c28e834b069e1a94507801d08d2286460590971c3627bc4f683410a0a351c4fc8a09140205b401243418a3a0d3c67a8a170682103c4fc816d10b50c3e22283990b0612e428e830f090e3ac47978da50a220d1c67a430f8aae10c430c8dd90a3a12e41cc801d1e921a9c330830f1aee08547cb8052888b10c400e84b909d21a0c29c85c888630e642c1801d0972147429485670c060d3c25986110e4a0a4c21886190c2e02342d281bf175217aa1eec9611f9e25ea1ccc543003a12e42e584d51dc2121c29c8eb10a120e64222861107b9172e25c85db0a72180c00e854309d218442e545db8c06150c00e84b90c22172c29d84e88b9700142f28a1c8b93155c35345c78612422c00d45b98a5215fc3308d770be116d629486650bee14222a1c4b90a5214747a4856703d910c629485430d8d007600e84308a930d2c7c7401d8a3a152425c85b50b62120428e8321122a155c34282e91e46007433545b58b7212e42da8481095614741a583b700660d344a988e712f622e40ef89eb00ae1c622e2cccf0cd516f62e78d508b73147425c85b50b62410c24084ab0776160c7b7866b0d0a15522dac5b50863159c7c7426984d210c21e4c4810a52139c8618f2d094a35a42b583c9083a180c23645b5897216c411184810a3a16d428783410bfd16d628e84b901da16c411180eb09020ffc7b7866b0d0a07b22d8c691130915fe29480b28afb43ac4b04569837e06ca2b3c34b0a39155e28e836b0aab2e4c2a4c34b11cd12e63498970833306644b3430f9dc213a450d8a0f140a28544f984b9061e24422a1c4ef0a771a0c71545378a5215b228fc78b1201147634a8932866708dc1ac83330cb217ca0e6c69317ad01661d784a4804b009413e81cd00b21b3c64444fd90360c9448a44df88ea0f82268c4770209131e33484aa898b149471544579b42060221fc30d16ed08861108a40887315ec10e43ad8afa0eb2219c66d1e1910c63358347217510be44a89810ba625ea20ac5ff055242ea209c3710a8510460a28b7a87c71c7482343db931225ec2eb889482331f64208802f072204641f183db010a013c1008bbf071615a425343db87220f8c2e583db08fe138c20980df1856006a208c02f009a021420844139b1a0f8a208c3910d550f8e73383c2878f0a24540438d8d16133c732866902f50e2615a82bb119505ee7d4817a87072474191889c86c305ac423435d85c60c621a1c381070a2baa197c66b0613123c246801a860f24a41ad894a85e7211c191885485a70e7c82442c192520c8c45442bd91520ae4442419b8ae6066c2b542a18b061854164429989422fca14ac57b1d7d02ce353856d016615aa149d0970b510a3e34990ee816f01240df80b6851707fc1244187945628c40c38a2885130e041ac837f14462ab2143cbcf18660c5a130c48f0195046612284df0b7a006408c8083042108c60ce83432205) (ReplayFast.packedGroup 6 0x10cc81a8459130104960768d9b12e2051464386d712ce049448a447192660074708847112ce25c423c8145079a1f242898bd30dae1252092c1251bdd125648a8685016511c62408d9b213a14a460c40d192f619b406884d50222003400e88630a92138c273834b03da2624342836b1d8625d44b388e7035a3efc1938953112a3c04101801d0f9e1e3c70990990a2625c46ad8d6881a3003406884e308e2044426a801d12f619b4431898912ea259c0d68fbf1c26254c289851512e212046bb81691ad11246171831a888b03b46c540d188e213c42228f8f001a11fc34184fd13124074171897b1266206c0d380d106a21d043d888b90c4a0d647ce83170b820012238c00d09ce115e4bd844509fa3e3c17186850cda262422b83db000a24cc1a88207103622e418b81a705720d6421d44578cda00741a88398888b0444431443189024272211c5390a751046792856e881f15bc792822e87df021404481c087372d145a68b4a839f14d43534111869e0442093c127167104461a9839b126625ec00683db000a3e3c2e781110cca073c0f6411193120034073800509560d541d2861106ee22e44c282b90222374a077c0ef00810f9e7fe831a87370d4c78f8989003a0d541cccdff11710df637b8d6886ef0a5c4734341849e341c12543358cca073a14bc1df117101be82683d101ce139c0dd84ad0ae615b401984230a06115a030c0a700dd008e02b8a8a801b2584011800d066a0dda006c00d00460cd44b38ee1069e25d443188e70afa36c41cd876b0a26147a006c341004625ec1be8297066a218c473857d06da259c23a83990736144c294897100c222e40ef800d074a3d543018984801b1184867842d07ca015427c800d0f02135437d8573034a05da1cdcf4917250e66011895307ba11d424d8769182e0c8448a8f490c06144c29489851c0e25c21bec3351f1d0db62978d1109ca0db42ee8467037e15c21bbc8e7064224541b9c2e906d6360a1a3c1ad0f1642621a0c02305aa25ec1a5834d003a1ef44c488e711721e5c19381df0642225476a891521ca260219bc5291aed0cd61a58022852f0d3c0114281833a057424786d0836b14a484e8fdd0a1902961d4885a8047258401180a5052e008c05281b50502180c19a893305aa0074770897b12ce25d44c2886308ea3ba45548d7d08a20e942be842511ce0f941a88ee704ae22e219ac5290c123dcc7ba853b06fa13ba140c933014a0b541aa83530c0625ec45c898511ce095c16d8ec703be2a2438d837f050106d60da8960851f1a142bf41b580460b540da828f12f61b5400e87bd0eda254c4b3827b12e90a5e29c86090a750a3e052893300460b5429486090a760a5c1a8828e852f008c052897b0c0624cc16a801d11ce1f2416d8bd30f12261414b868517250a5e29486a706b23f4c4768334851f14a430182970d0a18342bf86a70c1e13bc1b8808d08ce15a20dac023051e0cdc4bd835506a606d42438683068106d616a8ee107ba06d21a0c5391a6e405c7a08d97045d0cde14780a51266008c16a852906aa0a5c34286a706e2359214bc8b9003a1f245e9898504ae2eec48a428f8c0602920dac8b9003a1ef45548d7b0f2e11d424981df11bd047e79d8336817734b428640a59266008c16a897b017626244b0801d014a25d43c887bd0d2e1e2c3b6871d023e144c29c8ee112ce156c4808e5708a2218c1d2842d08e20d5402a89851172095c141411f803a25d43e48bd30f221d0408f89150d0a1a9c1ac81b511ce0d4445c8625035a09fe1a98862836b33b48398255028209fc2868169836a261208fc01d0f922f4c17086d71776050412a8eaf0a1609fc4b384730cfe2612052c961003a14a4052886301a21f24147874117a619cc327857f0d4e0d6419a816909aa047a0b4c0d711ce0d440b486251171029629480a5122a0d6c1aa88b906820a5c4c243418a520fe42da8d770a1a010c3308db50d4d0a5e2bc826b84ae09aa147c529003a1e443de87c90e822f4c14789150d0a1a9c1ac82af06e2116c0d981a5052e18941a888b8852f0d6447390731f1e05040df83f119b50a3e00e82e10dae2eec0a08255213a09fc23989850af21e920dac3e510d1041e2948106817702ec4b041078afe0d143308f2c817725ec05d898900460b5400e87bd0eda254c1ee89750f5609ec1f28d3712cd02ee4c4897b00460b5400e895307ba10cc3de89810eda1a04308857f130a13544348f4707ca34bc4b340a58d0a15fc353836f06e2116c1cd8d671a7213ba030c4610a6a180c1b985dc8047258408380bb05aa24cc03081b5051e25c44ba8863004615f405288e6851f25c416a8477003a25d443181451dd23a5c3e48451074a305c84784fe836b25c405d810706a624cc0da806105aa007414784d511ce22e47c982db0c1a25ec0ef86970f7a1c9c3cb82fd019a125409c8dd30372181c4c2428f88ee0d4c00e88e7117225d416d8e970f921f3c5c983a5182e1e3c34283770a261a9c3018359051d06d6030893306a20d544b881b500163b820dac00b11ce25d42be886312ce06b414b40a59dc2183426a847706a6007443181451f9a1f242898bd30c121b5c7f8891480c324cc08380bb05aa0d04052835712e2118403084d50ae6349c0dd8fda80c3007423b846115520e94212806107ca0734289856f036a)) (q (ReplayFast.packedGroup 6 0x118e0be806908c615ca39ece731b0e037c0758d6c8e1f367418044c7898e0c02369c453177912c627284b086db1a0c30686091a2213941b68cdf0e1e443436946e99b0a05f439945a78b021ba22d1c9010b4e3b92295c6810d9e19aa204c5e30b46065435e84491eda10240db852b1ee901ce03986671a311cee240901b1d351ce62c08d7e8e6b398c2d5464189e6133a2dfc3b32005074e2f18e7d08c220f40ca86bd0b4637ec1658449003602340e984088ad315a407a429f853e08521b4cd870c8239ca178c44d0b7d055617881548157160405541ed86d207b227fc65f09fd12c634184b084f3025c13c46cf8cc61b3a399c46108590a661ca82988e6300344be45a38b0a168a392c4831ec51c8600e8fbc879b1a541e6471f8d2237d2102c695040909d63368274841f121c1074717a0aa407a38ac2e320511c460188f268e1f13942979090888f14ec201808901fa111a386c2bf04951b3e33486cf21391c2663a80350789030e6888cdf01863c9480c4705811214f237ac6810de91c063358c7509423ec237ec47f1c1214840718f8480cb019401b40bf89ca02fa37ace950a691bce3348f6305ca11f40a390028de313542b98e868ddf14a40d980bd817a1a9a12fc48308f90806100825e8dd31a0419746e788f2146c1e646e3802e100a12fc25f03b51b8634884de8dbb357c688415982b2143a36dc80b04a11b6634a8691111913ae1d484ea8da7068426546d18cca4382367c52904621a9a366c3b305ca11f20aac15501951b0e170827e80f3183c0e784e700f117be33285290bdd1afe04282d080bb017412946b585460942359c2c50092094a358c37106311aae30b84008d533f9c07a46a5803635b47d4431f8d0a432c156831e8d37104c306860f18f60232343c48b0b9119fe5df84a487a30f44665467981ba35b232ec3090a1119665df86348cab04bc2b546418b0a161c23e463b87de15ba31ac38b1ac517f6044844f121117ce82c8d828be3160c7f945db80ea20945518a5515fa41e4594416b95462ca40b58b4e8b970da418a45c98d162f1a2e1c1390276012476e45c18d5205ca2dcc5cf0b5616941dd8d6c8b470ec42d145b38b9e16c62d583b11ae5162e32f857d8cce1994080457988ba18fa055c58501551176232845d011915a66088fe6839f1a141b881ce80df0d3c037456786be3ca22abc3e91ee1155623088f70329152606b83e08a8730447f9453f8a3206b46d644479d36111c29d453d9b3242c474d453b8902438229acbbf0cd5148e0408fae891f1204335436786ce0da4046448d891a123c20190870a19147e0098dd488fb03c423e451d86b21f5a288c505094e12941d7838a8a0b120c5df838b076e12b2281c58d0cca162c1c584a6847b109411e842889ff19942e184d289ef148427b44fba1a6129a27cc1b7027906f62e784611ee606f46c244f78782346a25cd095008e093a25ac689092103be07380ee818303040b144b38d1e3d0a258c52f0165125600681fa88fb038c00d447b88ea0412130c15104c111c6184821288b30d7c28c8dac88af07fc127443189123e12206c0c101e90d8e2aa8349801a262c499897b0cda0d8c48a433989c2346a190c2570fbd0a2607684fc8503184c30a808c84ff095c04c41d783ae09ca0f6c2e9033e0d2418f41e1835a01ee02b807a824b19b46fe41198a8e08ba068c14508f210c204cc3e908f2051419c84fe801b02644bd866d0232206c068800d003a0494473827f069e25d443181ad0f7e1e641a68377064224547a486030a26261439f88691ba611441f283a5081a10944a94125869602664bd8119103603440068281024a07841ab88b91266239c16d801d1846259c30489810aee026423987a883c3239c4998355064e22541638609130207b4473866d003a25d443187c9182e37bc4b38c8712e21204190866d0d2e0c9c37d87c917a630743cf878b0f7a06b416d85770cf61d743dc82fb03c211f423d8e8502ee050402a8e9b051a144c12a890119da12c435a85b2824b0a0408c881b12f6034400689750cda0d4c43181ad1266007460e87c90f16305c5e983511172049426a84e31c26259c28990990c1225c44c086031ad215dc4c283e51b210a0600680d10232206c13fc4e702ce183c03c41678a6a1fc208fc4f11b3504660878549021e3e3c13f811912ea069c4bd866d02ce043c0e180d1003a0d4445c903b06561d0444a82810daa183400e86970df61f245e9893302ce25c40a282050dae2bbc066891500aa104c0b08f6d0512047a140c27f02ce04644bd8975003a40ec3c581a70cda043c068800d0332259c7099099064a144c4b889150c123a6c3018685050104660878f8f021e0d442a4827f02ce25ec0068e11021e034445c893312ce069c08c84fd0d0a180c22b8481213a14a422c4457930a18340b3897108f210c44a984611002015422b85130eed1166304828185021a9a22bc6850d4e3dd41b88c9a88631df4702427f821e09fc7c7411982820514218897081a3046406881ed0d0a10ce174836b063104661a580d0822303c4071847f1f09034608880d1001a00744bd866d08ae24cc4c4886308e225d40d687cf0f921dfc5e9812503da239c2198971028a08146439073019a259c1ac85591b2604ec08c8314886700742408d9b1b4e037c07583a5215a) (ReplayFast.packedGroup 6 0x13ee25284fb192121164a983e912e1210e3378dfe9063160c0ed875a905734e41fc82c882a3054466744d18f061342412c9bb108226b426c87de9047163410047df8fbe210240cc4d908f5205e8608813935222f449c8e6b1235201606988bc86cb210443e88cd034e0d9219fc94b10f624a441f89ab067e2712398c837134a26fc4a28fcb10e51c162538d8d0cc23f12316c7050c591ad6230842d11fa063a1dfc1bf02c909ee16a801d0f7a1f5c3b6897712c61cc44aa827b12d101f61df807d00e6208a346c5e31e2d19fe22e818e877f01f41df88230b7f346433383008b5f0c04172829e814b2174052885e877f01f440c83bf006a208c260c5e31cfa2a521efc7530ead0efe03e834b1da20d22135c02f17be3b5c02641c1833607042b941fd81e219fa03ec1fd069629ec40c835100fa26144c088b9122a24cc2bd826a876b2fbc12441fd869620641a480530c3d06ae67f83df077904561dd85be80fb0d441a583b50b0601f418086690cc60b94173883080fb0ed42c1881903560d441a5807d19ea0b2440286db179e110c2278249180a15ba03ec03505fe0ed42c1807d103206ac1a8835306960e4c1df841d022a30142b9856f026213bc2608758822b160c2d78115000607f40ed45af8b063fdc4158796876b01f440c8351069617941de88130602202c3ab407d903206ac1a8834b0d6a01f42f283b507760ecc801830109421fb423e866b103e1a342d787708d6b20640d5835110260c043f686b490270d441a5866705ca1e5c0418812902335b42d44807976e10b23f6c0ed0946301440847c7810e096c3e346bb92460c9441b454b928a095c46243df8786197c0f343d787ae37621bacbbf095506ae412835103560c041a586630cd2199c17282e710850d0e35b87d1009a0ab42148081010a148c1d784a101fa0f7a156c6b70fa210b20d5c81706960d443f6881710320bfc403834b06ea0d441a988231aa2160c02983b9076229ec42280dd00360ab40ed82670d7624541a18375103e09241648bef0f6e06ac1fc854b167e25d235dc353102e0074403834b06a22064411805307720ec406683a5108a037400d858309aa04c440f82c907f235ec35d4343980a091c1a142ad97720ab2422c58306ea070c2798f9304ba1e5c1518b90902f206440380ed06d203c407185e506822ee430f82ad999e0ab400140b5976e0b4405a842c900f0d2c40388170c3d1c16481909f0e0a3b4a403c80706020b9c17286670cc619a41a5835110870d24418cd510bbe014c7fb87e30f2e00bc415c2a30491209e7fb81f90fc5201e40388259032187a411c34b0691201e1a5835110320a241a4858300a600d41df8f970726201a1ebcda51a2a0e741eb82c8903f022c042800305a2074412448198696205e8468348901b203449b48159a4a006a21fc9ad1bda269a1a1c81506860e1421f481595aa0c3459948138db63fdc12547ad8db61eb4156824890231f442b9480d923222ec73589988e9326a43a489388ea319a43a844938f7e35ec55487990925202e2c781e783ce1e1a403c2c901161e5a402c083010a189a401cccf0c3d1b6e15182d08d7f35ec48d46b58d7e0ab435a46bf8c4e1afc36d47ff809204fa3fec049037e04f23fcc68f18911aee4d186bb1342145c4d647f787fe0e8a35dc9a310d626b435d891a8feb268c4d5845313191fbe4a289d71fc2274a36bc6d713420514435429f84a60a7c12741e583ca17fa3f6c9151316258449988b91c3226123f3c93b209622fa3f1c053206a10523f0c7250f2a42b41fd8ed28e2720fc41c8713106d1f7e4dd89ad08f621f23eac7fd0fea1fe43ee87f68f9b021c04087ac8f97276c4e5851913691e7e19289188e8f1f0c43244058f3e15bc20287468f3f431c3cf47c78a9e15ba3e2c87710b221bc42a884b15ce21923e1c93712320a6c4c847c18cd21b3425247bb8cda3cca3cac0170f291ede043808105a11ed619288548f5b0b4487840d190761fac414882f101e20dc40e80d10ff51eae4358939117a26344d0810300ae051453a47a590f20f823cfcfa707451e763498695127d1e6e2b1801a8f2f09b4001418d90d6268449c898d031a267a3cac3ff215907664d5883f10f627140ec894a8eff3ae43bf4027935624a443d89c5004e252a1b2c9bb133a275c4d6836510f91e4e4a08d7b133e26b443589a10dce24e23c3c3f70bfd1e167c4850a8f0720e44d384dd1395134643a8839134e13444e0478189fe10c23bfc9c1170a269a27bc4531b45052643d89ab138a252c41f8149139d0ce6270833918ea13da3bec4e106720e4427b477b8bd63432220c44108d91dde3a788a68eeb110c36e47738b1210c677e843100351dc672482c88ed717ac2d243ed88d20fb23b3c5810b150fb640d8967122a1d941f6427184e2076a3b2c98912a6114c4ba47638c0a10023afcc7311991d76123824119791d6e029903519e91d6601a86a88eaf00d41e147559bb20e8a3a9c017002603d2113c2390466089c5a847518cce0e8a081c99f0206246a3a7c89707d2227a3a6c2570e3d1d2e42089d1035221f23a4c2571179188e15186228e8f36dc1d1474581a606462e88577032115c67e485708893073c3a285290176112420181b5002e05723a2c36b02e11cee240873b0726143a3a0c2e90ac63ff239fcdc30161))) (q (q (ReplayFast.packedGroup 6 0x4374139810305c61a1414fc2430635026649e88090f4a191c4d489a1133e263449c886b0e920262121c0cd09de3f6c07c85ab04862a3c45f84df1179040e3a98407019a040c7ed8808823324f41808d8b0cce16a41d083a502063f6c3e789011be502f605e85bf1a3241dc0718d6c817b02f41718d8b0d0a0c440ff81fd01e2038c24f8d6d0cd502f603d808101c603c46b681190cd2198c36687c1200602f4202411981e2038c6b685a909461b1c380408186020454263407b80f60bfc08c807b05ce0b9433480810d9e42b41ff801b001a014c017890681030d4403d82e50cc60a7c30182e30cce0204200804d0f590a7e03d82e306a2031c30181190cce23bc029840100e21e7426c8307061e1eac2b287b4823301ec17f84c7022a0032040c081010a0462126ca250f91066605e840e80f701ec00680531ffe0c0203dc29f06a2066418080cd21ba038c07888610c0609340e186e303c21ed403d879e83330a7c1a88d5300a61d6c18084a302f206641f6429f86020a7c3a9833f00190a7e18080e301e221843018301019a0d4414d834521ba038c0788ccf0bca1aac14f8341000a09045dc80088d5700643558bb906811aae35585fe868b0c041a890dd019a160c6a980530eb60a6c25187010d460d140e1850903c113664d988370e6213644d2430f903a20e4187882087ab20dc4df89a5122e0f52081c66f02062082404c9c30f4a1f244d089a9131a269c3c48f9e89d713ac4044325864a246a402c90f124622bc48f8e05124d13ae40782e109d509d63ce891b1342267c4d389a51272204c5e282e10e6e09d2081c66f134226a4081898d07d227c233ec59f1ba615dc4ec44eb9012207441c8829104219f42bb847509d51f0e40e8839105220bc419883b08f2145414a46e390ae22ba284c74703861ed403dc1af00f512363cf87b5035e2a2c558805710090fbe29483ef091a06d428486e3210d159606980010536015c3e140bd8aca02f225bc84b10ee21d425b8872925721d42e8887283c31fec40e87eb03c220ca48ec9dd133624a44dc88cb10f62714361894a922f269426e89c892231a5434889488ac3232404f85611185242646480c91189241e0e18123103507ce12b81f282473a1c09149038dba34440448cde920321e470541919176231c45e819111891d163fd88bb109622f47c9874511890cfe7d88052860f0c1c567833e9107014c4188f9711050a6e45887fb115e212c14d88c091fb0c1c01344018026004430c861704da10042ff412389da048a40fc161033a067c35347c781ba046c03b81ff073911067938031007201a421280851d9d0fce835801a85e3362c06e88e284b70d147e484410381079633286850b9213cc1788775198640620afc03509de3f6c12e82cd03ca1e5c20e842107e6020c043825b0f8e01340af4771806a3f9c2ec81e68eb7362c029803506961dc407680dd1f2e22dc3ad477185c6362c02985830e021a1401a8d5306a63ffc45983b308fa1dc4042804d103d11be30b86191aa633d45dc846f009223f2237c18f011a059c23748fd876a04f247dc3b308f923de08a8f8091e331d473f48ef8cd2198c20a83930d9e100485b8089045d089601a85831f2e302c11287e291db1a0c18086690daa105430b8e488d8f1a8c1a2c34501121b1a475c01b03fe236422b48e38d160b8c211c5d900350a2e1a9868b05c6183c30684130846150c721808d1eda117421484250d6e017c1d7828b0035238634582e30c1e183420986d51c86117411e48df81ba0e7246ec84f04e1220607880e31101236631e82488d6b236480086b491b3400403443398d160ce2468ce311ea234ba1cec68b05c604a46ca905902f6089400d839d09a5083e7188f51041d0c2618488908fef164c77f438f871e0c520afc15f0bb5032e1718d950236234410180dd0916032c1a58f1c8fa30c243fb45f785c60d4c6c587d104ba1a2c46c85f702f61d64018842c91b7092435b84288bb715142ed48d9885210940188cfe8fa31f4400348d59b06007c82c84c31b2d22ce6c580e301e2333c1718353069612043ca88b308f9234e3328643912241ba1e1c643078610920f3cccf03ce006a468c12905c6046c0ff8ccf02f5001e31b800704a5233e7e48cf70629195632a856e916f2f3c45acc0f0629221e66788870cc243841ff801b116707fc0ed826711270c54448cf1d20b2142a0fec0e301e2006c63a81fc86df1a141b78c78911b03142e448898496012436d42a384060a8c7954887865e17660ff831a8aff1a1426a857f0bb23a1a441c61904d92206433801a90df362c07680f103ce21ba43fcd8b01da03c4342835305c6219c437c47d03fe21a62f2834090cf0ebc720803e90c31a14667885f8cd60c6c0ff8bbe90bb0b8c1668300898b1a2c262485b89de0a3a2dac44f059114f66ca811b0406416478e8da882e305c40e7852906de353405d452b8a263d3a126c025049905e636785370afe0c0433081792139093629485b509021e54285852b0bca093419bc0fd02f23c940d9424d9b3214f467383c1010e1edc10a824c804b14a42da8337004a3dda42cc2571075215e19287fa90ab1bdc87141af834e06bc438459d93aa26544e989d70b3a26fa429c8771d0a2732349c68f0d26271a428cb851f8e1272265c4d509963f6a426cccf091d) (ReplayFast.packedGroup 6 0xc0424881ff0406237c011807d00521a2c081835105c60c043ad80f91da2187a081c103004601f4014843712820d441718d8b019a437408c80bd0cda0ce409181af0366251c43a8205138106ce4c289530aae25c20a7c8e300f9046623f81192039040e011807d00520b8c03d8e3301c603c466740c784ba040a014c023018e008c03e814f00520d440c890dd019a25040d983a50b523e5432f88b70922090c0948678836725044c283250365053e011819101c603c40a781d7018f031c4c5421d91b20d020ebcd6d1a31053e01180290c3d05260f889b6817b02f42ce4029804601f41a8814f0eb600a40948365018f259406340a59fca416420883788053008c03e83510eb6053c0c882e30052075c06e8ccf014a006c80281491c8108567708792814b01f41a882d503ae037466780c121ba033417181ff03b6099c10a8457180a04c418a8d7120b21fc47a980a4842b01f40ff84910ce60b8c0eb80dd199e076c1338215009204c418a860506b2371c82c87f104f5085603e81ff0c720922052cee10f2605ac05241d780fa03041a890dd0606085c2778fdb04ba1d4c0cc865f20de1244806820302ca01347f280070336176a0ccc763200900a6011807d03220d4486e80cd029e1d6c2f2802901ba200c04c82a3049e092c02482d0805313bc12d80288323008c03d418d8cda334a0a7c02300fa0b8c03d80e301e2333c42f802300fa0d443ad81498ce6031e4bd898b12ce25c433680c38a361fe205ecef713ad02660ff82030f2d01ee6c5807c80470d44011402783863e4c2798123035e2d12011c023004e003434185bf1da2178c68c80351cfa199c47d8d1c805302640914027801a030c03d802900461a0c01382e306de362c36a80cd21ba432c1ac80bd1d4e04a406e81ff0d4902f648881c3029213cc7c98123035e27fc2b08cdd0c49009e061802900f6008c01380bd0d5e031c27940bd804e00a403d80c308d2008c05e80e901ba35b40638f5d0b5212243418391099d031e07480dd1ada033434184d5042a16a205ed0dd019a070c2798f930ea63ffc0918407035e0e6c3a3402780461b5418086670b4a008c03d85a90fb2173c33480c312221a0c01384c90a26066447e40278602199c2d2802300f60b940a7824701861a0c01486690b521f643208e1b0b9e0e847fb81d7018e244409980bd09a60d642898199004d053e3418ff70f9a092411785410c4504662c2858708fa362a061c023001a11fc06180e301e235b447b85a881870c0408a84aa81330b543ce814907aa13443c887cf0f7e1d142e885770f621dbc3cc8bbd01321fd426e814f1325026642881910fea2ef203dc02300f60034341858300a60894476407b804600342c188f700a500a6011852f00521b743ba844d06f618ea014c07b0186008e1a880990052008c07680e90d1a003204cc023005203b406e80e901321a14171818c8133046414d8023005203b406e80e9019a3b84006809903c2204410ac911074a347435f8d7b05ae26a44d389390e9215ec1ad821c83c3198432f85a921c23e5c81a41198052008c08c868505c6037407680e9031b3474408800c82330a6c011802901da037407480cd0232247413a8d6d03c216a448883a51a3a0b5c4c282150af60634192c66f061f21e47854215842a251a0f0c91103c2367a14dc35100f6008c01480dd01da03a4006858300a60cfc7cb83951fee1f8c3318882823314a408383370a16198408c4113928e21d44e08113124902064ca89d5128a21cc4df8081028a0fa42fa40299b1600a2040c54b13a900a6014808105360032183c4810c5a366214dc3010cd2199c17385a904ff42b41c98f668103020413ec5bf0019085643a89b51382265c13f88c6810300a41a88081042a09d649e82d5123a09d425b87c917a61e24406880504fa0ea478689470226270213ec9d5128a39ac462421581020d44014893d0602247433385a503c3173c0cc41b3934e15ec0c641999172210c4b040bd878e1f12040c081001900a61a8802900f71d6c0064051936a269c26b89ca8053003402883510046160c6a980531aa20c044778f97181619a433184e9104e1b6c123802880a3003402981150601008e05e807b00a2008c1718685023e1d4c1a890dd019a11240e1812309da06643068403036615a4016807483671b4468c419980a201ec011844905c61a1405e811f09da3a1c066835121ba048c0e18287035e27fc59b8a8b165e09f42b0411f888e390429d40bd9b16008e05e811f03323a1c27683510386033486e81230dc61ed43cf81af0045066605e8051023e01ec240844701c603c429d8019206a3e0a091c1c303c1047e05e805100f60fbc29b84ef07de06cc294844701e23a6c00c833701fa021c10a8637068104662948198817b0d44028807b122202f40e1811f1d0e13b408c86bb09d6123435b812282330c04334866705ca0b9c2d490ad120e00bc81a40bd80a21b3c180405182320334028868500f60d441718287017a0a6c2768e87127a1e944048749140d0a6e02881190d0a0b8c07180f1062207fc40a847d177e390463a83a30b0a003208ccd8b00a3014405e807b019a1f0c1a890dd0a120a6a028c0bd00f60144743893d0f861ed419288790209014605e83010cd20142081c7530fed02f6006835100f602f449e811904ba)) (q (ReplayFast.packedGroup 6 0xa41a88023019602f42fb4027804e033401c80070052009403e835105c624d4011806905aa01cc77087bd0f921db460b81e5048e013406e80e9016a1e6c0ff84910cbe00ea05ac7a50449013649a82d50f7a1db40f287df009a0d7c1f084df0cb61f9a039c351004602d407486b480d3009403e80270072001c011802906a2346476885e3107a197c63d8555092201a477084e9040601cc3328303042e103413581c30c86176a01cc027000e008c014802500fa0d441718d5305aa02fc06e80e9110e03040f38ccf003207fc0ed849104ce0f0c3398461007223ac22e8ee109d215147a98c05034605ac1ac87d310f902fe00380291aa60b54012802706a2008c16680b5038613b477085451ea62d3c3a5838112ca1f4a05ac4ef07be1ba2003c025000e009c07880e3004601f4345835105c6219c0a74007816a009403e83510052008c1718d8b01c603c407681230cbe02fc0638103040640043148007031e02247e84103849208741658bb7031e40d421640c783fe237205fc0ed01e20d0c3f682ac816b009403e83510052008c171802701c603c407681e7199e07fc0ed83410c6e17ec31c88da813300d4388407b91be01f201dc1db18660c52014c0250c3e009403e835100761a2c01480990cca080c171868b06320de40d083d71b2d00ee011802500fa0d441718027007601ec05f80dd01d2200c04c82a30bca06ac05a824a817f0b540668935059a075c3de87c9020620943b68bc10efe3c246ff875e80f70094013803b004601f417183510606085c0298583074a0ee40af80990ee20374418866100f609bc06681b3042901ee04c807b01121edc1648249083a04c40cd407b9ae20c5201dc02300fa0d4407180f110060da4437402780f600961a88023004a009c01d8603017e05ec47040bf8046180c1b4828a807702fc01382e306de1a1401180250c06048c01d856302f6031c06e80e90845031e3428569006a00c4086842d08560dc42328c52807700940138685017e008c301812305c60a1c0bd80c701ba03a401d41d98d0a1ac201dc68505c633fc0ec801b1c8200ec11e41d9803207fc22081da82f7009401385e318f61a14171831906e21772091c2e300460c6c0ff8880804f00940138073001902fe13e8024804f00940068023107a1302012c3510046009c01280bf05c6046c09481ff1b160374091817b0036079c7a88397007d048e09482e305e216147d540bf804a1b5401380250246003406080dd01d2033421b80bf05fe1e746b685a91e5e0e94239893303b219bc48d886b1342268c1ad8145035a27dc11589f483b31ef434b876d0e6e126c36b891a8247009c09181d8804b009c012802304ea158c12d800d01ba04a434282e3004635b42d48771050e0fca13ac0250d0a009c12d80dd01da003409482e31ada09ce47885a884b7362c012424790d621b46d88870848726bc6d889bc844b267c4d08c871345079649c893b1b62250a0ecc5e506020b947fb88890b5d0096012800c82f303b43798300804b009c01183690246033407480dd03b20094488812f1dc235b42d483a51af61afc49c89a713521d241ad82e1087104be06e80e902f214a40978d6d0ade16a420e90e1017635642864025804a0fe4274846e83b3009c0118369024603742d98191931222e40c881b38cde25820c8c79d1bfd048e01183010e1e046617282e707620ee400d4027801a009c27e868500460da405e8d8b0daa1d4c08c84410b5104663a9868503ca1d62013c4fd05c60dbc34280231b16033408c812304ba1d4c136819110ba15fc01381711222164c2b4847309da1d6401883e1016a2a3c45e41918ea60b5406686850f3a13645f9866b0aea075c0818bfd0b360e9405a81b3038613b4743882d032106ce34281cf08b61bac0d941d790f62b3c41f81a703b106ce26c879d05aa03340818bfd0b360e94216817d0de2064634b87a50e8621ac45e88210572069c1c3412389fa21fc011411989fa362c06682e306de1a140118369017a2444865837101fa0c6c08c83f1079d04667ed87a512c1040e26c892b0ba2251c4d389c11d723f2c41c40bd86d2014c2c183b107721aa418086671de2400a011c35300450136807843e80470d2c0114027a1c23d443354023804e008c026853d00f9013605e804d03220374011807d004e04a4171810303fe080c1848319040607fc33090e100360fec3144103804601f4013849101f3198418a82af112102f6026819101ba008c03e802702520b8c443404d804624d40268fdb017a0f748048190817b0134011893500fa0d44171875b0602437412e8fff04e616a432f829e809b0644013853b004603c407c844707f601f405e905b0902224c4348083009a213a07cc8b300f902f607880e3004e008c03e83510eb6111c1d988108053124403e4027804601f40c8802905c6009c75380dd03fe080c1ce4027804603e408183bd07ba046430f80bd00fa0d44014868b05c60b540c890dd019a250412e87530b261244101901d004e40040918be108be02343e785310ede360c265885106b210fa091d001038218a425d863a8233008c03e8351128200a4345810301f2064408c80cb05c6124412e8753116e0664332820311a9046603e835105aa0f7400287910f7e1f6c3cc84910fde0f4c04c40f9804601f4014868b05c6) (ReplayFast.packedGroup 6 0x4bc35b8f7f023d04be0038df1005600946c580ed1dc213a405f860f000e04f40be8c15023f2a3c45c4115805600946c580ed017e183c0038137042204540979032817f003401280bf023e160408d85bb0b49047e01580bf004a362c07682e3025203741a8800d0d0a16041398611050e0fac2d341198d6e05f409e40bf817e003208acd8b01da1a14171800706ba04041349026817f009401580071b1604a406e8d6d0ed502666b6832e805700ac04c8025017e003434282e30b021ce40b34099813204dc00380bf021b09747fc4099826e00ac01282e31c6611fc0ea810c80570d2c015860f017e001c04c825d026e0844068cf4b001902660158609017e0094342802b0c1e001c09b8211185612847ca800c809b0454335402b86a2009434280bf023e053c068816b02be0b8c08c8aaf019a05e40038e8709da0b3c0268911013200ac0ee838916c505e608f802510b602fc01280d105c61a1408f814f023205ac3a98bf30cd60f7c22041198ea616241668efe81a30d440af814f023e02fc0668007059e43745e7861101a213b47438a8f0131034601282e3029e057c5e78611017e047c3a98007039e112407e8bf31b82046419580d082d716040b3c7590b51057e01284b5029f009405f811f04ba1a141718007026e409c18c4137804a1a14248411f801a02fc01282e3026e052c08f8dc10942398208fc0bf01e2038c012868505c6053c426811e829f02fc01282e30d0a053c33582990b51053e01280070b1504de01282e3017e127c07880e3026e309c37a4137817e001c012849f0d0a0b8c08041238bae21ea08ac1db177d044e45d89971332225c0c98936821b001c2138ff88197096475b8572817f362c01240b589c6364a054c7f3113a136c45040258696009204cc8c9117e1b8445e407d81ba03a400d407395522262034c899110a211c44b87771146015c1d48a9e809b0b3c45380bf110a223c15e81148073250c49c84d7127500a630c86170119009e44c89a50bae26aa012c353004a1a0c01385390d4e08bc0ce8da8804f009c0148f4b069100a60268007004a00a421b802706da0d4401c80b5127a01cc04c8b5905e601f4034891480fb19bc4a3890f127e06b415a857b08ee0c12026c603004f01f40138007009a0d44089404d804a001c708835100e5009e3088351004a001c0138903009a232c494894b115217e44ee82b503e501360038025004e240c0898b5901320c8c0658924804f001c1608007004e044c012804d05222d643ce8fef064610dc01c89250cde0432026c027000e044c15d804d0646246c492890f1242246433785d50d2a13da026c007004e044c16780250152179c0264113859e2284445888f108e0af41ad81ad087627ec1158a0a820709541f28cf48153001c2c188f70ef5009e00382c1000e00947088027007219bc3ce8683103e426c0548b59020604362ea8dfe81530b3c445888f108e0af444f8145159a0c34586402586a20092015c9a510e626cc23d8836804b00ac30480a9000e0094086807302260c8c4944113800e01cc1678bd102262d6411d8ee109d22614499811584ae2e02089c07312222d6415b86310f621cbc40b4025800e0b3c054802b0d0218445e881130a521bbc0128237045e067484e850d083a107c039902d0bda0f6c0048b5882271a043088bd1059e207c08c811505e62d6415b83231226243c089891e822b232c4a5887b13ba271412b8145056a2c42054c02b0c1202a2063c1dd0f7502a6086802b0d02001c0548fef01da36640638179060d031e2c08115091d02a6054810d001a001c06382cf12220da448e82bb08d21d9450687c9182e24cc4b8897510c6321c4b340c7800e031c1b48348815300ac30d80070c3a00a427380ed02ce12b4054813682330b3c44288a7111e211c15e889f0227095c0a28b10821b1844015c3510055040e6758112817b174c1d490ee816b02f4450407b828a227a015c363020600ac33381190b5100ae03d810305ce199c3348007005604342d4827f0169043633381150b5101ee081810d0d9e001c03d410d8cce23bc0294103821a040c0918300819717540654123800e03341c181230646246c48789210cde2dd46d84123817e223c44c869509bd04361448300816b02d4063410386920c0401480e901da0374081812f021a118432a8d6d0d4609ca086c3010052037408185b3025e03b40c84103860200a406e80ed01d2001c015807b0bde20440f087008057180c003802a81eb077433e8ec11d49032e15b86310f621ecc3d387a1045207bc48740b5816a0e0c01c832309ae248205ac2f307061e7401c8323218224841a3891e80f701ec03e80b4818f02d444240bf9142227426b8898817b0c8c49040738db201cc44240b5913e229c423889d1116223c361889681330c8c493407d8646245203dcb59110901ce45388991116223c034c2570cde0932026c4690eca0aec7548b9a8073246c19188988053001c7f740279a2241140ce8cde800f009c17188f3000d009630d86810049009e03e800d211a001a012c529036a194c11b400786960d4c003402386be0c82003c0250052001c0138039009a01f434582e30046362c24881ff0406083c03d85690ea60262026c07d06a2008c68c883d03a616fc2c287c701ea13cc4464039804a01f4013868b000e)))) (q (q (q (ReplayFast.packedGroup 6 0x25c412d8975053e039c6118c21095613541d2866d0f7e384c3cc806d03be167c2bb898080db243447a83811e5100ee073872505363ff42ca8481069e098439f803b000900de45c80ef02d60d3c03685cf05162efc023824f040e173c023825305621a4c33687bf0e36039c0038595000a029c01b8055029a0a12053c66d0f7e1e642418665074a06640a6867c80db039c6118c2109563d4c34989750b2a42ac26a85cf0cda384c62381a508a201b41a785cf206e04d418a8241040e18fc002406d830205fc051806d014e094a0b5c0e7184616546cc84812156339c4ba819302d61cea0c9c14118460d3c07785cf000e19b4150819305b624ca0b5c50f0f0a0ff481a808702d50a866118481069e24d4003866d0282064c3d485771302081c125833d0629064e48688f511ae146437640ef8b2a003407788b8829322fc46688c10ace22c2077c19302920a6c077829f85162efa14dc0e7008e0edc032428b83fe10f2077cc23051603bc349800701ce12ac1d2827a85130a24335428b9846001c12d81518a8a16547a985e516e605360ef88e68293039c0c98c23000e36641a783a5126a0a2c077827a8083277c0a489488077039c6cc83b70e4a3ff4130804103fe308c077848102a2197c0a6803b184a0c5201dc0e70e4a36641db8ffd1fbe01040ff803a829b36246bb86050c0e0534291808c82a3039c6cc83b709021c9461181510cd617642c9428b83260d3c0738d99076e120412d828b0cbe187c148cd7707f216d2145c0e70e4a3ff4611866b0c3e0a262c881f2813f230c45d809f1196157c1c280f2832707b40c9427b8cda3894877890484b3244413d41939172039c003866d04b213542568d9b074a064c349828a8327039c6cd8c230a8a001c7a986932076064c3d8890b11fe1b4c47442599846001c336828905223d4c349903b0fb6096448688ff11ea384c1c0869e84b319b43df879903be36cc12c89808523001c073866d1b320e941a78935051743bc712825912090a266118007051215147a9869320761e2c0c9890b11fe3b2447441938b2a38940ef83a516e6064c2f2428981ce19b46cc83a5069e24d4712890b057209fe3b28da284fb348c6c5427b9c4a239207ac68b1d2a082c07a41d385d6074a13ccc5b031d027627384610a2236147b981bf031e02743f4835684eb369c6cc8131049e092431e880684e7139c135c51103fe09ac2f2826f8496093c0248d29062909ae273851103fe0bac7bc40ef81ce1c9434482070bc20cd476d84bd0b1a03ba12dc0e70e4a1a240c98207076e0f9a12cc34f01ce17841038c7b0c120cd4127870508d612ac0519067058641d40c041939792064a03bc077012909360ff824a848f32b458f424589ce1a140e780b30a66018c11ec2030e1902561bc9059011202520f9c20103e6080c25e4211808e084211bc68b09ca2f24266852f03f507be2f98efa816f179410381ef0c361874031c45b011a182c03180b6845f172c18a8fe5027905f627380590d12140c10e82af045e0ba40be85050cd508be7f2822b840e3de409e80471ff90876103872d1f160bac31a421583fe091424085630c921e6c1c5806301223b7409a421180ce03ac1db8036841f0ebc1fb875484032efc0f982ed01be30c404841f3977e006c2e283af07ee37643a841ef86e20c520a8c34f07f212047f4841502a21e120f6c595001907260e48e1683cb05146fc41958c0206520f0c66d03be2f320cac3f90bd206520ebc2e31c62162426241d383fe3a9a0e4c2f70f7506e628185e10b9a0cd427d4029839e00a208ecd95023a0aac08d41b78752126a0dac77d0ab106ce0ef8e3c836311e41e640af815e11b208ec011023906ae240879482fb16340be41a3802e1a1a0c9cc2307a10646003871481ff163407f41878b1e1e1a02cc48300b1021604285fc82fb0bbc100408b81160a8203fc67500fd05ee0d88af309ea15c20bccfc91d55044e2409012815b3d2c2ef8113040e093c05686da82ef40d432e416b837205fa0b3c2e906d60c7a0afd02d0949057634282e91e9207b4227854709023c8c2478ef5013216141dd8da71b320e2c27840d19bde03420a7c1ff054904de272813a825f15ec3a641198766129208ac2fb02ed02f624080bc8177120405d848e8227177c86240ff85d60faa07ac431003619a41ec84d281a3382423f84e101fe1722017c2531e2e00bc2d540bf8276435c01790108157139405540bd8e2e1e1205dd1030f09023e1fc80450592113c04480ba810306dc1df4073990203f2038c20b1ef101a62308654805719546c28463037e0274214402587120af2008c353069602fc304802b004a034405f860d023610dc30782e303b21a1434c80070e2a023408080151b16121c0ae83510c06390c039801108ca08f2008c0070d32009401580bf01a210dc08d860d0e2a183c17181d9011a1a140808d8b002a05741a88603090e390c039893d002201c438480690102044c16a87bf0f3203d446380bd117901ce243893d08e6023c257862b20663e5473e840b08ca0e9484288010d6e05f45db811909aa12ec0398115045a08cc0c38a51147207245264115823e2d845af8b2d022a290208fc239070a28da08ac27915b5034605f80d106a2003405f80250056183c17181d9000e362c0768115026e37c430684e91dc2) (ReplayFast.packedGroup 6 0xa2c00d402180760d3401080451f3600cc01d90fb016a19b40368f5313021f245e08f09131501b61db803b058e00dc240806d049a1e6c0488157058e08f42bc406d876e08542408315112230941538d6908420a32022c0330e4a00ec01090fb016a0b1c01b808f076e3ff41a680450a8a3d4c0ba801b177e07cc04880bd02c20c4c0cb8b3a808b1204036816c806700ec01090fb016a00dc022807f0b2a42ac673803307822efc1a687e1009900ce16380470066094c124834d0c91011601d802121f602d401b804500ff36641a6804d8d2619b44b3898b10c625c43738932808b16548558ce7009a333c00d9035008a06ac7a989350cda1f2402fcbc10d42262a026c3a5058e011c12985cf0099008601d80210e4a017c30f803b004201fc047c4ab0cd208440ba837480ff00ec010834d126a16543928e0300be17940028037000e0e941db8ffd00fe15147a98acb0cda2ffc87782fb120901fe240808f00db197c144405f8d12081c25e8211179202c2010c03b004202d42348595000a179402683a51b3204d202ac693007d0136336834d126a00fe8778980804319b401f86930f7e1ae4010817f006e081c01d8595074a339c02680471a7a0f045df8f450722370c3ae90c90519013612782490b9e0ac40648999139a03cc4ee4021807e00dc0a6866d00422f243498f53095213544c587f90cee21b436489b08043081c0a6803b0c261624003866d007e1a4c3e48bc10f7e1ae43cc8f530a8a11a42ca83a51c920114077802107820e4482b85cf0b420bec3b28ac68043081c2c48013008e3b6c12485cf0562166c318802113c100fe01b8689040e12f401d84811b320e9401f873b130a03242e78315049e08c40b5403f89020d3430a889280771654006804d006e001c0738def00fe029c2a286930076033402a805f02e603ac01f83af071607fc1748fe305d2001c1d283af03320e2c2e781ff03b6093c2e58265009219fa02fc6930cda1f245e087bd0e463d4c0a880ef05fa0a7432787f91299015601d80eb009a00dc0738def044605dc02a838b177e083a02ac2e9029d00ee03f804d006e039c6f780a71ea61a4c2a280070cda00ec3e487cf17821e3c360805502e6017c03684ad084a13546b5406d876e2efc0ff8e5106763e2a02fcf530d2619b43e48bc10d821f3c3c787bf0f3212ac25383a509aa19f42ae829700da23e202ac66d0d261f3c3c787c917821efc38d87990e4a3d4c02081510292374c1d284ad1e4e135402a855d070a0a1201dc07f009a05dc174805f007619940a78bbe8077013403f817700be0ba4392803701ce37bc0538f530d26151400384ab094e13540a385750cbe333c048831902820d6401d829715660be43d4884b118623340d689651b59051e1d2869305d2001c0a7801b02aa059402482cb04a6173c0cc405f876e051c33081c702ca119402f842c82ef00dc0bb41518d2619b43e481491782077c07740bd871e0242053c04d00fe00dc0738def000e05440758741031e02f410c80a70a460ebc1fa8c2d085502f606f80eb1bde1e6c0ff819f0cbe09d425180bd010e09c20cfc31700e6309474d418f8902088c0b64151890201fc026803701ce37bc003866d0b2a366c3928d99028e13541d281510cbe05b40538f9b0f7e1f243e789750f322f0437c878f0cfa03bc0ef82fb0b46212a053c0071e46086400d852303fe172c053903d0896063a0b6cd7700863624291819f1d99054624081470e4a3ff46f7848f063607fc101801b0b263c8c100407f806e039c6f7800700fe19b42ca8693000a1f245e081511186233445f8fa1118d01fe073807f0902001c2ca84ab074a00140b6819882ef001c1ab404d83da013205fc1d30ab20f641c5409f8192165412c8908809b00dc003804d017e027c00e81771bde07a20bbcdef0902033433685950f9e1be43c7897502ee369c26a85a310c505de24080df01d6128c6738177206a21540ac844f0a9906ce0f08980813f037c0758207029a178474a83350c023b6c82b8f9b1e8a2fec29d809e817f00dc00380e7036607a405ac1d308fe138c05a81a3017d07a633686930f922f043df871b12ea259c473898b12a6218c45c869f00ae077c1bf828483c319b43df879906ee36ca0d9c66d1b320e9470d81a50f7e1e644c0857711ce355c45c41a58d1e21f448688cd0366267204fcf530a8a001c33687c917821a2410384bd021e085c181824f0496011c1588e951db63d140b1814901de077c0f08ae116a63284585404d806e165404f804d000a179403f8def08d204d62a28f530eca2ed203fcdef0b2a179400280df01d60334003866d04de06940f481ff040606641d28da70262094c3db82d1014e148c0a08d690b8e0f94429898b00fe2602026c0df01d6053400382071d2a096c344813505d23c0419d804c84b712040898f4506ad05fe5e484aa8043192c010409f8b2a001c336817f000a17940d287bf0f9e066435c878f074a02d46cc8f5302a2027a0d2c68f140624340ef88cc833319b40c9c27b21de231a0bfc03701cd05ae023873e829b138c0fd41358cda1a4c3e48bc11ea61514234814901de077c3b28b6e81df243447f88f503e2235a073c207000e3dec1ab40a789021e1201bc355006d00ee48688f50ef223e201bc1ed006e03bc0038c23053622e401d8f530d26)) (q (ReplayFast.packedGroup 6 0xba401b8021000e001401d84e51b061ff41b3852d08be15aa01dc8e712c200ec3368595010a0f742cb81bd131600744b384d512ca0162042c01d117226040ef8577031900ee473801d1316259c4c0896508ea0212002c08f0b2a0014336803b1311023e02a8f0106b200dc11b866d003a1f245e0898b12ce19dc34e40558b2a003402a866d126a24cc4c5898106be37aa02ac595001a00dc11b89671266262c33b89350cda2a1a022c35f0f5e3e7201bc1ed00aa002c01b8055011e011434584af0042043c003866d0b2a0c0c4c0857701360f741d383ab003a239c4ba898b117219d40ef86970f7a1c9c3b6809d053a0bf4789893305ae0b7c16e904f038e360c356820308ba0d6436f87d30212154c56e409d8cda3c4204dc007130215dc336801d11ce22e40ef8cd2811f1a2c10385e1097101160108960806f00dc0108044810b15dc0e4405988ea3da426f40458b2a262400280450016016203cc67500cf1efc1e587d680cb1a3c31740598cda00ee00e8398806f081c01d803700aa0c54753904f17920b5c005898906b21a241d280070cda42d400e88e712ea24cc45c82b9097e2a240d6898510c6061c891804701ca019202ac021008b19b42ca8ee1001a25d44b3898b007f19dc28c868f1f4a3d0a01dc98902de00844b08021000e19b42ca801d0f7e1ef43cc876d0076125c473403b89aa125477040378b2a00342ca802107ba0ef42348765142619b401d803f006e13542498960807717940028bb0806f165401083dd077a11a43b28a130cda1f245e9803704ee043c10b83030b5a081c01f8b7d09aa13a40e584af062a413c0fb8af506b21c1c385870318021ca40f1818b065a35ec8398938806f16540108037001a165401d803f88d20ef40fd83dd1dc21d945d74037804200dc10385950077001c1ee80050cda00740c940378b2a00342ca8021006e13a423483bd021e085c18181d3062a3a9c8278c0f04620f743b28af516fa2c746508b88806f008401b8047026201240518133062a34a41258315030206748298595077a001c2e784e90d16074c753904f097a006c04d83dd0bca0f643e8809e806f092401087b709d20c548278c82804300842738007006e01bc01d85111b0a07fc04e82c7051609240968d628077008401b806f00f2139c2ca81b500760d3442a8055007e080c10380450fe2144c336808f1315015622f8084807f0b1c2ca803f00aa029a01fc2c7049100ee010803709ce00ec0ff803f09062efc1c58047027500fe0108037007e00ec1038595036a139c03780cb000e01e43368d63094a069402c812d0ae615b42288513074a019c047c9650ff1019e43e88cd0836267202cc4f904a60b2c7b6845f17ee195201fc03b040e07fc2ca800700de01e427385cf007e03ac06f8bbf094a40d4058808e808b153c861808c807f3874047403b8b2a00ec02a843d049e165401d8055007e01e4273804480ab06d403c806f09ce0124096856d0ae60c540d0845f00ce153a022c0070b9e092442782cb045e0234796808e807f139c34481b880771654003807909ce358c70e84ad09061a4c1e08047049e173c2f081b2806f00842ca803b006e00fc05b8244807f084427380591ffa14440ba817d0c3d00de01b80210d0a139c0598533039e00fc10180a4807f008427380370d0a02cc2998595007600fc02681cf0c1601142f28250809b04b40578572808b008401d80370d0a139c0e780b30a66182c30e864c807f073c34284e7016614cc3058d630cd20dbc053808d040e17943594037804200ec02284e70cda16541aa80050bca00fc07580df006e2efc02684a5074a40d412580550163080c273885506fa056429380a58ffa0232033c85506fa149c1b340378032339c7eb8036809b1654002866d177e12941d2903500aa21541be81590a4e182a01fc4e70cda38742568693074a00fa022c4e70b2a08dc103850306aa013405380eb00ce01145e484a502f60a3415480a50629029e2738d63095a120c0fc83c0809b16542738503040e19b415882bf058a01340758067126a2f243df84a509f61e6435c83a520ae173c6988e2f045e18c414089dc809b2f246b1403b804200ec2ca8272807716540068021007601bc003859509ce00142f2808f0902215437b837d009a0564293826f04a6080c79e408f8d2606ca026c4e706fa149c137824108aa04f201dc207000e139c01d8bc91ef612941d2826f0b9e027a01dc59509ce08dc103803b01d6037c74a806f008a0134344808f025a2f247bd822b094a0e4c20a408f840e0922026c1790db5011624081131e8a215201dc4e71ac61984334803b039e02cc1b78533011a06fc3ff403b89ce16541358e1d0d26139c25683a5000e165401d8005033100ee6b1848309ce12b4103821d07820abc02383b5027d00de075838b1ffa1762010c03b006e029c0108045011e07b46f7834d01be013424081692159023e03f86031bde023a053c595001a00dc01d8021008a187c03f8def0b2a0034047c34d0356013203fc0eb07163ff40ba406d8f3a3cc44294045806e00ec01080eb01be3a5403380bf0b2a003402240678d120ba44118534808b19b41038689179201147a9872112cd011605d8087112500ce4c7899310ca24dc4c88515036100860f6803b00661c9402280211b3212ac793848500ce) (ReplayFast.packedGroup 6 0xb8c6c580ff0a3e11f2013c0bf06a602fc1a88595000a02fc171802d0d12162418d820b008a19ac23980110cda0d2c300893501ce00947ed87910f6218c405e80270bae04143f940458b1219ac5df80f1060100b605f8353017e00cc022806d010a0d4401640898fe6211c44f888f1132069c0698204805b165400280bf05c6150c1a580870d16362c13e875304ba00d401888d11e4e00b44538899112e1d3c20c4085817e0d4400280bf0066011404384e11c1201b434582e300220d2c6368e3303fa0a1c0ea8317022e40e4616809b14422a3c09587f280db02fc1718033008a1a2c044835106960214016c005010e077405f82e30022362c12e8ff900da0c5c01690390139022670480e308fe14842e24085800a211c05f8033008a075c1a5889f111e001405f87f3034e19b40908204808b02fc1a9804480a30cac4104045800a1654022842f017e0d4400280bf0022021c1a5802303ba0142011c8ab014e229c011888e808b001405480bf06a20112036c005010e077405f8011062a403481c804b013901162ca866d000a02fc008803301120334043834b008a01b463680b5010a001405f80110696011463680870b2a19b4066806d03ba08242f48a4504722d9460a903916620e045b440b59ff202162f481ea80db24d43f988ab108e227444781a70dce227c0ca8f61112d0116043859501ce009416780df03ba22ac0538045111d01467d980a08083227440c8898806702fc1a8803280730cac40e4033817e0b8c00880050b2a014404280331b2a046c155834b06f241645e784c303de10bc09480f4806702140288033016a02fc1a98011000a19b41a58d8b088a24d4020806d019a03b434b8039047608d41f140b98656206a042c005010e014401980bf00220b8c336834b1b160d4c49a80cd010a1a2c2488bcf016a180408886970e3a02e4063823b0656203c823883a818f070c3f2888f114e095c5954087810e221205cc599046a1fcc4508899111e137481540b5800a0144054c595085d021649a866d0152021411d8235010e180419580b51799010605f8011126a40ec020406d9096230c46688bf117a36bc4584051817e01b41a98011000a16541a58d8b088a04a406e80511b2a046c155811720722f3c82c8c2d01ea38b405785e9001102be42588c3119a22f445880b91181014605f806d088a362c0668011069624d4019800501da02bc0ee903b00a23ecc020c7db0c020102057c8c3119a22fc05888bc80db02fc1a9806c81430cac41d406d806603ac31580bf00220b8c002866d0696362c49a80cd018e0444050808703ba1eec7d985751c62180403640a1926a19b43f987e5114222ac42388851132223c1af82d909ba02bc21d8e850d9210d405083a90566050c3b040c7817e362c0668011069624d400280c701de021c0ee87bb0cae15dc07240ef8cda03ba063c0bf00220d2c49a80eb05c600143368e330aea03bc063808681df22ac452900b111d03ae05f835301d503b645088ab113202c444e40eb817e004400280a9010e03ac0ee86510fb60cac4208833105207c440740eb869602fa054c7e50cda228445580a909662272042c66d010a021c195884110661fac40781ad06be0ad421d408786561fea042c7e5114222ac05380a9113a11644474033817e0014019808706a60212073c8a9065620fa043c3511b2a046c155868b05c600441a59059179e021c10581290f01021e2be8002810b00142ca83db017e0d4400280bf0022021c16780250386039c2dd8b3d010a2d92073c4b5017d021e1678025038616542f38087167a02163f281dd010902266c580be810f0b3c01285e7010d00ce002859507b602fc1a980bf06a200ca043c1c301d62cf40d78712808301044e64033800a0b3c01280bf00220b8c336834b1b1624d406680870112045c6128c2d01de03b406e812900e23a5410984710f921ef4607801b05320e7c7a98c170eda17fc2158b9901ce090c03683e9006503be6c58011022e30b41ac80cd06960b8c0e1851f1ef22f3c10580ef08fa00b42768e87024e2a3c3ea40ef85c6147c344820b08fa13b474386a90b6e2e7a044c68906ba02fa043c0bf1b160d2c00282cf004a00442ca85e701be021c08b808901da03c40774089859e16542f389350cda1f2401c8bc1011237c481382ab03aa000a077c1c300962cf452982330fc9021e00285950bce02fc008834b126a362c16780250cda2e5407580ed0f922f0401c8087179e02265bc88a1115607c444e4087972a2e0c1988b1701fa021c04486268073250c01c893b007e2532075c1c307022cf2073c86b044a24e2028c66d0f761ef432b85770eda269c028849881cb1e0c1f089a681bf3aa42f38b6481970b3c01280b787b602da064c3dd077a2daa05fc0bf11cd030e300842e817f0c9c0028894817b048c42340b986be145c0f28145017102ee49a866d108e223c455889d0dce227a05bc5ed16c902d642c880e81631f741c0878c815f2aa432b8124814f19d433b889a814b097418c90270635028e51b82391659027e5ae82391485026e04d809d844e088451e409b845a086c1198a46811f230449a884b119a22c437388be810b230c3fd81a9109501e6175817480ab1a3c03c403b8c8a06da01bc677018500863fd8329115900160038f8f03da01541a6808f00aa))) (q (q (ReplayFast.packedGroup 6 0x3e3c000802d0e7a1d9484680790b06014c1aa8e3707662efc00d807f0122170c26a800f139624144cb87cb002d003e0078974802f19c470a400d89ce19645df81188003000480a40059f9209e2000c02d015a0034002800109623e3a000c02d002e178c73e800d1aa6001406d80d10aaa000427280ab0346006200bc005005a00347c781d309ca02ac0d18017003206ec09e8139043e013200cc0d509ca0a4c09b804700360e341c885a8802f074c06a84e5002e04ec09e81bb0525005e023801b076216a2006c02d000a003400c8f4b002d00660e7860d0c1e02347b68467082d005e016800d002e001406d8f8f0032239c06d8eed12c2354c010898b13020e046f640219dda22e44a98863130a42fc37c8fac8033354c204400d805a02b44738989002e00b4776800d069e260400e87c90f1222e400e8933045226146a885cf1bfd0036006868508660d5a006c017000a00b44c4898112ce3bb475688b9001a006400e898b0fae0d7c0114019803a262c4b0886312a61a5c3eb86fb070242fa006c8b91d5a3bb4010898b12c211d401b897100320d3c4c2857b003a24cc777800c80470d3c49940219d5a00744c5896110c611d42a487f90c66135429540198b060fe402182910b6a022c0a9828b04d9000655280210d8a03dc3108000802f00b400280170bc641dc73e8a110cb23e3a00bc8e7005a02b43388005005a005c3428f8f09ce01bc1e4814b0166144c4c4898112a6259c00e88b910c625c434b805708f20a5438e8283039a040c4c24017800a00b47c784e7029601bc4c589810ce21a3c3e48bc10d2e1bec43188b91312254c15c8de100ae0c741c081148003015c00086b700c2094a006c93304522612002d01512ea003400b8005005a178c34d4005802e00340168f4b11ce262c4c086711f1e19d400c87f9000a145c4b8401791ce19c40068003117200744bd8f4b13023e3c00b8603130a15ec3df87a3066624cc0ae834f1e92009c43185130d91005e001897b12ce19c406d898b007e13540118ee0801b239c006802d0ce222e44c480ad130200bc0e9837312660ae400b812f1309005e4c4801d0b7a17c400b827e805f262c45c801d001a00b433889810cea00bc4c2803112660ba428e8d82806315ec338874c805f16f42c1898b130219d44c487f900ca145c3b2882b12e10036473800d1f1e00bc0568980805f262445c801d12ce19c40178ee112c2137c01880d70e3224ca017c8b90ce200744c4873d0eca18ca006c00d005d00c623a84d70cf61a5402c84df1552036406783ad08a618ca017c9671316239c28c86770ce21fe2016c00312f5004e2bd871e800b354c06d85e31cfa121c345800505d2071c2d28d830b0a004c2e0850f02b602640238ed1005e024c1658184802734e4812400581b6001401684870d1a178c0098047106a0254838402d8bc639f441e879a804f13543078f931dc2104c3068f6d011a105c0248e4b0279008e2f18e7d20ee284400d8bbf0716170c048401981f637ba00bc80b00360ee4029400f8a32156c6d58f08800b003c00b848b00ee4442001c0bf0066009c08e80bf06a202fc01383530b2a0014019800305c60044336834b1b1611140948935019a0374038873f1d2a006c2388395073e3de45e785ff0176006486783dd00462d5c18787488047165411a81dd12110066008834b017616543368025059e023c0ee80b68007009c01980bf002200142ca834b1b1604a41a880030032020c01680230bd2013c0f5402380462212016c2091ff10066314844f08861952001c027017e362c1a88129088a0d2c1a98033002200142ca802d000600c407c80c1116a00641338039007643741e28081119e17a421783dd0caa2a845a38b1f1ed62de41b0403b919e01a201ccea90bce00941678b79162e211c03d888e8063165400280bf0066009c01680030252362c06e8ccf06a211141a5835305c600442ff81db214240d400d81e70fa203044678031055e0c52018c10f0caa17a421783dd1ed62de45c58b7f048e2bda001c0bf004e04a46c580dd199e0d4422283530066004400285951be20c4c7fc80190412000c04085e9085e1d5c01883dd220100c63998bb70d7900b66c580dd06a204a4222835305c600442e2831b199e043c2a88df11ff217fc00c82690412000c1fc85010a0e0f1404080c30ade43741ee85e901923dac5d98b1f15422d1c00481890dfd009e05f8353017e0d4400280bf05c600cc01680270076021c185834b0cda362c01c8045006200d402580891e4e02840ee804100a1012e171834b0d121494718904509fe01ca022c02d0d1202fc1718033004e00ec1a58039050e362c12e84310096414a01cc595000a02fc019802d004e00ec6c5825d05c6021c185834b0d12004433685890ee638c40fa8759006202240ee80511b06021481c80390752027a01dc2e30df9009e05f8353017e0d44013802d0066011401d40419c1a00e201dc005017e00447cd85950082014404381dd01421a24171834b050e362c0668f790ea608340258031006a01b4469866b08e600ec042c733019501b602880a110923c9c01dc03b007101063f98041108d012e10680bf1b1600141a580870d120044336827d0d5203142db906f022e224481c804b185a0224510823f00110116013802d0d1202fc171834b050e) (ReplayFast.packedGroup 5 0x1434582e30636000400280031b16001c1a9810d1b160b8c0038e3301e2002a001c0050002001c00183530322365408d81d10696362c1a888c50022045c81c8c2d0bd210bc0044005800a00b47a580050002003c009c2e300e1003e00080050d12003c009801505c601f463a8016802b0004171800500263de4007820b0b021a246e0825f002a005e0038734802b0d4c3ac400f80020044000835100060004003800f00262314167800505c617b41ed8f7901ba03a474a8353041601f41a582d3179e17fc00480e11859003e0018001000e003a002c00106a6004c000802d000a00441a58935019a001c00a801701d203746b685a915323d741d2839521c20c944b040178ece3ffc2d44015800e111405c8894800b0004016834b002603340088351000e0da400280e901ba35b42d885a9074a0ec42f5807d002a118400b819b0056007c1048314802f17ac0348513019a13544b0805f0ed2127200ac3a5126a3b846bd89a7135a268c4cf886b201e19d429f400586d20334008835105c6001c05287670cc216a472783b909de0054206801708c23dcc0e0819b000a3624800401781da070c0288075106621040588828802b17ac7ed82cf004a3aa45cf40139b160002007c8a3065620da006c22d023d00060009014801719942c2868b1ffa0402000c00100160004006803d005900364c48013001e0034016908d002a00844c089671dda262c0b389110f921e2400b84d5130a041c4228e20802f19ec00b83a5003900564b38f8f005a0004846800f001a004c0108eed002a13544c2898113160a3c348857b0cf61a140e7884901661ee429982d706de018a00ac02d211a003c006801300420054000908d0b5215d4333865f0032073c1aa836f08b60d3421281711f71008634c861e80273e3c0078013004600844b3402389aa262c3fe8028804300b40298015874a003400b4013805a35442e7800d1dda423402a8980801b3e3c000800f005a4234273802102be0eec1d9800d1ffa07fc8368255062200544ed890d13be19c40094015805a42340078f8f09ce057c4b280150ce2239a00ac68f0776003400a85b900cd008603c85831c6e003200cceed135a24347568f9b00b1003e4b3800f005a42344c08ee10cf6006400ec5a90aea3bb400e88e700b2258200ccee1074a005e4b08475003a2aa2007c989001e3e3c000802d002e262c00c86850e7a39f42d28a110b560e2c33383bb03b235b425e906f06d640c41aa86b3038a43dc02e4019805a3e3c39e87650b9e007447386710c5d005e03c858300a638dc1d98bbf1ffa19ac342898a801f259c4c48699005a423430f86990d1e)) (q (ReplayFast.packedGroup 2 0x16047f98d8b002e00d4009801a8007001434584af00020b8c00382f50606000c1a88d8b0012043c1a98191023a365408d843701ba161c0e88209069638c40b185a918560044057806b022e40e47f2818318d62924510826302163e5c36f86e508161b2c395832d001a08cc0518a8d160e025c02d40098002) (ReplayFast.packedGroup 1 0x311ce00045c9400380022454003832311290006001800500020b8c185802d1e96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28613 : (runProg 6 (evenMask 217) (s28613,get4 s28613 0) p28613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4505 u36 36) u60 60) u100 100) u124 124)
  have u67 := (R (R (R (R Z4506 u36 36) u60 60) u100 100) u124 124)
  have u5 := (R (R (R (R Z4507 u36 36) u60 60) u100 100) u124 124)
  have u69 := (R (R (R (R Z4508 u36 36) u60 60) u100 100) u124 124)
  have good : Claims4 f s28613 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z947,(R Z6387 u82 82),Z947,Z947⟩,(R Z1919 u69 69),(R u119 Z2852 119)⟩,⟨⟨(R u71 Z320 71),Z5064,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6923,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2115 121),(R u121 Z3055 121)⟩,⟨⟨Z500,(R (R Z5406 u60 60) u124 124),Z500,Z500⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z7296,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,Z2332,Z3471⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5700 u36 36) u60 60) u100 100) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7639,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2535 121),Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4866 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R Z6717 u82 82),(R u28 Z975 28),(R u28 Z975 28)⟩,Z1957,(R u119 Z2873 119)⟩,⟨⟨(R u7 Z344 7),(R (R Z5176 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z7014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2171,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R u28 Z556 28),(R (R Z5492 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7384,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2425,Z3550⟩,⟨⟨(R u71 Z751 71),(R (R Z5766 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z7772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2586 u54 54),Z3787⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4903 u60 60) u124 124),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1002,(R Z6795 u82 82),Z1002,Z1002⟩,(R u71 Z2012 71),(R u57 Z2933 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5290 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z7158,Z1212,Z1212⟩,Z2221,Z3353⟩,⟨⟨Z599,Z5565,Z599,Z599⟩,⟨(R u94 Z1481 94),Z7457,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2444,Z3615⟩,⟨⟨(R Z805 u96 96),(R (R Z5830 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,(R Z1761 u100 100),(R u119 Z2652 119),Z3854⟩⟩,⟨⟨⟨Z288,(R (R Z4997 u36 36) u100 100),Z288,Z288⟩,⟨Z1056,Z6889,Z1056,Z1056⟩,Z2070,(R u121 Z2956 121)⟩,⟨⟨Z473,(R (R Z5357 u36 36) u100 100),Z473,Z473⟩,⟨(R u57 Z1248 57),(R (R Z7212 u75 75) u82 82),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2269,Z3425⟩,⟨⟨(R Z649 u69 69),(R (R (R (R Z5670 u36 36) u60 60) u100 100) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 Z1560 32),(R Z7517 u82 82),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2480 u46 46) u64 64),Z3689⟩,⟨⟨Z884,(R (R Z5872 u60 60) u124 124),Z884,Z884⟩,(R (R Z1816 u67 67) u100 100),Z2699,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4811 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z6479,Z954,Z954⟩,(R Z1923 u69 69),(R u119 Z2856 119)⟩,⟨⟨(R u71 Z331 71),(R (R Z5090 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1110 94),Z6937,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u121 Z2123 121),(R u121 Z3059 121)⟩,⟨⟨(R Z517 u3 3),Z5414,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u28 Z1347 28),(R Z7316 u82 82),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2342 u110 110) u125 125),Z3501⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5705 u36 36) u60 60) u100 100) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z7662,Z1659,Z1659⟩,(R u121 Z2544 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4874 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z979 28),(R Z6748 u75 75),(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z1974 u110 110) u118 118),(R u119 Z2877 119)⟩,⟨⟨(R u71 Z364 71),(R (R Z5190 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z7059,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R Z2186 u122 122),Z3317⟩,⟨⟨(R u28 Z565 28),(R (R Z5506 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7392,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2430,Z3585⟩,⟨⟨Z771,(R (R Z5784 u60 60) u124 124),Z771,Z771⟩,⟨Z1729,Z7788,Z1729,Z1729⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3805⟩⟩,⟨⟨⟨Z184,Z4931,Z184,Z184⟩,⟨(R (R Z1017 u82 82) u92 92),Z6816,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u119 (R u71 Z2019 71) 119),(R u57 Z2938 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5308 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z7167,Z1224,Z1224⟩,Z2236,Z3372⟩,⟨⟨(R Z625 u5 5),(R (R Z5582 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1499 u125 125),Z7470,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2450,Z3633⟩,⟨⟨(R Z810 u96 96),(R (R Z5841 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,Z1765,(R u119 Z2658 119),Z3873⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5015,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1064,Z6894,Z1064,Z1064⟩,(R Z2077 u100 100),(R u121 Z2963 121)⟩,⟨⟨Z480,(R (R Z5371 u60 60) u124 124),Z480,Z480⟩,⟨(R u121 Z1274 121),(R Z7234 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2289 u100 100) u124 124),Z3443⟩,⟨⟨Z653,(R (R Z5679 u36 36) u100 100),Z653,Z653⟩,⟨Z1591,(R Z7537 u82 82),Z1591,Z1591⟩,Z2498,Z3707⟩,⟨⟨Z917,Z6043,Z917,Z917⟩,Z1879,(R (R Z2716 u100 100) u124 124),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u67 67),Z6589,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1931,(R u119 Z2862 119)⟩,⟨⟨(R u7 Z335 7),(R (R Z5127 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z6957 u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2131,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z547,(R (R Z5445 u36 36) u100 100),Z547,Z547⟩,⟨Z1378,Z7332,Z1378,Z1378⟩,(R Z2347 u125 125),Z3517⟩,⟨⟨(R u7 Z722 7),(R (R Z5730 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z7701,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2551 121),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,Z6764,Z983,Z983⟩,(R u7 Z1981 7),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5233 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z7078,Z1182,Z1182⟩,Z2191,Z3322⟩,⟨⟨Z587,(R (R Z5527 u36 36) u100 100),Z587,Z587⟩,⟨Z1461,(R Z7409 u82 82),Z1461,Z1461⟩,Z2434,Z3593⟩,⟨⟨Z780,(R (R Z5800 u60 60) u124 124),Z780,Z780⟩,⟨Z1744,Z7810,Z1744,Z1744⟩,(R Z2635 u55 55),Z3827⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z4950 u60 60) u124 124),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1021 u92 92),Z6836,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2030,(R u57 Z2942 57)⟩,⟨⟨Z452,(R (R Z5325 u60 60) u124 124),Z452,Z452⟩,⟨(R Z1232 u96 96),(R Z7184 u75 75),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2240 u75 75),Z3382⟩,⟨⟨Z632,(R (R Z5656 u36 36) u100 100),Z632,Z632⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7490 u82 82),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2454,Z3647⟩,⟨⟨(R u65 Z849 65),(R (R Z5852 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1789 u3 3) u36 36),Z2667,Z3877⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5040 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),Z6898,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R Z2082 u100 100),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z486,Z5381,Z486,Z486⟩,⟨(R u121 Z1280 121),(R Z7261 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2293 u100 100) u124 124),Z3451⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5685 u36 36) u60 60) u100 100) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1598,(R Z7561 u82 82),Z1598,Z1598⟩,(R Z2505 u128 128),Z3715⟩,⟨⟨Z935,(R Z6209 u75 75),Z935,Z935⟩,Z1899,(R (R Z2740 u54 54) u55 55),Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z6675,Z971,Z971⟩,(R (R Z1949 u46 46) u54 54),(R u119 Z2866 119)⟩,⟨⟨(R u7 Z340 7),(R (R Z5155 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z6988,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2159 u46 46),Z3211⟩,⟨⟨(R u28 Z552 28),(R (R Z5462 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1390 u75 75) u92 92),Z7366,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2407,Z3527⟩,⟨⟨(R u71 Z739 71),(R (R Z5748 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z7720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2576,Z3780⟩⟩,⟨⟨⟨Z141,(R (R Z4896 u60 60) u124 124),Z141,Z141⟩,⟨(R u28 Z987 28),Z6782,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u7 Z1992 7),(R u119 Z2911 119)⟩,⟨⟨Z387,(R (R (R (R Z5256 u36 36) u60 60) u100 100) u124 124),Z387,Z387⟩,⟨(R u32 Z1197 32),Z7124,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2207,Z3335⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5549 u60 60) u124 124),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R Z1472 u30 30),Z7440,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2439,Z3609⟩,⟨⟨Z795,(R (R Z5814 u60 60) u124 124),Z795,Z795⟩,Z1757,(R u119 Z2645 119),Z3833⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4977 u60 60) u124 124),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1044 u5 5),Z6885,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2055 u36 36),(R u57 Z2946 57)⟩,⟨⟨Z460,Z5339,Z460,Z460⟩,⟨(R u57 Z1239 57),(R (R Z7203 u75 75) u82 82),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2246,Z3388⟩,⟨⟨Z641,(R (R Z5666 u36 36) u100 100),Z641,Z641⟩,⟨Z1553,(R Z7508 u82 82),Z1553,Z1553⟩,Z2472,Z3663⟩,⟨⟨(R u65 Z856 65),(R (R Z5864 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1805,(R Z2689 u36 36),Z3881⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5053,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z6905 u75 75),Z1077,Z1077⟩,(R u57 Z2095 57),(R u57 Z3031 57)⟩,⟨⟨Z490,(R (R Z5395 u60 60) u124 124),Z490,Z490⟩,⟨(R u28 Z1291 28),(R Z7279 u75 75),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2316 u46 46),Z3456⟩,⟨⟨Z679,(R (R Z5694 u36 36) u100 100),Z679,Z679⟩,⟨(R Z1603 u96 96),Z7586,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z2512 57),Z3735⟩,⟨⟨(R Z942 u3 3),Z6279,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1905,(R u119 Z2758 119),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4797 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,(R Z6395 u82 82),Z948,Z948⟩,(R Z1920 u69 69),(R u119 Z2853 119)⟩,⟨⟨(R u71 Z321 71),Z5066,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6928,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2117 121),(R u121 Z3056 121)⟩,⟨⟨Z503,Z5407,Z503,Z503⟩,⟨Z1341,Z7298,Z1341,Z1341⟩,Z2334,Z3489⟩,⟨⟨Z705,(R (R Z5702 u36 36) u100 100),Z705,Z705⟩,⟨(R u32 Z1614 32),Z7641,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2538 121),Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4867,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,Z6719,Z976,Z976⟩,Z1963,(R u119 Z2874 119)⟩,⟨⟨(R u71 Z361 71),(R (R Z5181 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z7031,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2177,(R u119 Z3254 119)⟩,⟨⟨(R u28 Z560 28),(R (R Z5497 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7386,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2426,Z3566⟩,⟨⟨(R Z754 u75 75),(R (R Z5772 u60 60) u124 124),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1706,Z7774,Z1706,Z1706⟩,(R (R Z2607 u118 118) u122 122),Z3799⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4907,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z1003,(R Z6798 u82 82),Z1003,Z1003⟩,(R u119 (R u71 Z2013 71) 119),(R u57 Z2935 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5296 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1215,Z7159,Z1215,Z1215⟩,Z2223,Z3355⟩,⟨⟨Z602,(R (R Z5570 u60 60) u124 124),Z602,Z602⟩,⟨Z1485,Z7458,Z1485,Z1485⟩,Z2446,Z3619⟩,⟨⟨(R Z807 u96 96),(R (R Z5833 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,(R Z1762 u100 100),Z2655,Z3861⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5000 u36 36) u60 60) u100 100) u124 124),Z289,Z289⟩,⟨Z1058,Z6890,Z1058,Z1058⟩,Z2071,(R u121 Z2957 121)⟩,⟨⟨Z476,(R (R Z5358 u36 36) u100 100),Z476,Z476⟩,⟨(R u121 Z1265 121),(R Z7221 u75 75),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2272,Z3427⟩,⟨⟨(R Z650 u69 69),(R (R Z5671 u36 36) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1566,(R Z7518 u82 82),Z1566,Z1566⟩,Z2485,Z3690⟩,⟨⟨Z885,Z6029,Z885,Z885⟩,(R Z1817 u67 67),Z2705,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4812,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z6497,Z958,Z958⟩,Z1924,(R u119 Z2857 119)⟩,⟨⟨(R u71 Z332 71),(R (R Z5100 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1116 94),Z6942,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u121 Z2125 121),(R u121 Z3060 121)⟩,⟨⟨(R Z518 u3 3),(R (R Z5415 u60 60) u124 124),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u28 Z1348 28),(R Z7317 u82 82),(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R (R Z2344 u110 110) u125 125),Z3503⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5707 u36 36) u60 60) u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z7665,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2547 121),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z6749 u75 75),Z980,Z980⟩,(R (R Z1975 u110 110) u118 118),Z2878⟩,⟨⟨(R u71 Z365 71),(R (R Z5192 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z7064,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2187 u110 110) u122 122),Z3318⟩,⟨⟨(R u28 Z566 28),(R (R Z5508 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z7399 u82 82),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2431,Z3586⟩,⟨⟨(R u32 Z772 32),(R (R Z5786 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1732,Z7791,Z1732,Z1732⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3806⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4935 u60 60) u124 124),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1018 u82 82) u92 92),Z6818,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R u71 Z2021 71),(R u57 Z2939 57)⟩,⟨⟨(R Z436 u75 75),(R (R Z5310 u60 60) u124 124),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1227,Z7170,Z1227,Z1227⟩,(R Z2237 u75 75),Z3373⟩,⟨⟨Z626,(R (R Z5584 u60 60) u124 124),Z626,Z626⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7475,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2451,Z3642⟩,⟨⟨(R u1 Z814 1),(R (R Z5845 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1779,Z2659,Z3874⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5019 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,Z6895,Z1067,Z1067⟩,(R Z2078 u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z481,Z5374,Z481,Z481⟩,⟨(R u121 Z1276 121),(R Z7239 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2290 u100 100),Z3445⟩,⟨⟨Z654,(R (R Z5681 u36 36) u100 100),Z654,Z654⟩,⟨Z1592,(R Z7544 u82 82),Z1592,Z1592⟩,(R (R Z2501 u110 110) u128 128),Z3708⟩,⟨⟨Z921,(R Z6047 u82 82),Z921,Z921⟩,(R Z1894 u5 5),(R (R Z2717 u100 100) u124 124),(R (R Z4749 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4838 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u67 67),Z6611,(R Z968 u67 67),(R Z968 u67 67)⟩,Z1937,(R u119 Z2863 119)⟩,⟨⟨(R u7 Z336 7),(R (R Z5132 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z6967,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2145,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z549 28),(R (R Z5450 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1385,Z7339,Z1385,Z1385⟩,Z2401,Z3519⟩,⟨⟨(R u7 Z723 7),(R (R Z5736 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z7702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2556,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4887 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z6768,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u7 Z1984 7),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5248 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1184 32),(R Z7092 u82 82),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2194,Z3323⟩,⟨⟨Z590,(R (R (R (R Z5530 u36 36) u60 60) u100 100) u124 124),Z590,Z590⟩,⟨(R Z1469 u30 30),Z7414,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2435,Z3594⟩,⟨⟨Z785,(R (R Z5805 u60 60) u124 124),Z785,Z785⟩,⟨Z1746,Z7815,Z1746,Z1746⟩,(R Z2639 u55 55),Z3828⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4951,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R Z1022 u82 82) u92 92),Z6837,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,Z2044,(R u57 Z2943 57)⟩,⟨⟨Z453,Z5326,Z453,Z453⟩,⟨(R Z1233 u96 96),(R Z7185 u75 75),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2241 u75 75),Z3384⟩,⟨⟨Z635,(R (R (R (R Z5661 u36 36) u60 60) u100 100) u124 124),Z635,Z635⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7498 u82 82),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2459,Z3649⟩,⟨⟨(R u65 Z851 65),(R (R Z5855 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1790 u3 3) u36 36),Z2670,Z3878⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5045 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),Z6899,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2083,Z3018⟩,⟨⟨Z487,Z5384,Z487,Z487⟩,⟨Z1282,(R Z7262 u75 75),Z1282,Z1282⟩,(R (R Z2294 u100 100) u124 124),Z3452⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5688 u36 36) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1600 u96 96),(R Z7564 u82 82),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2506 u110 110) u128 128),Z3729⟩,⟨⟨(R Z938 u3 3),(R Z6219 u75 75),(R Z938 u3 3),(R Z938 u3 3)⟩,Z1900,(R (R Z2741 u54 54) u55 55),(R (R Z4766 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4847 u36 36) u60 60) u100 100) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z972 28),Z6691,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z1950 u46 46) u54 54),(R u119 Z2868 119)⟩,⟨⟨(R u7 Z341 7),Z5160,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z6990,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2161 u46 46),(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z553,(R (R Z5471 u60 60) u124 124),Z553,Z553⟩,⟨(R (R Z1391 u75 75) u92 92),Z7367,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2413,Z3531⟩,⟨⟨(R u71 Z740 71),(R (R Z5750 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z7725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2581 u54 54),Z3782⟩⟩,⟨⟨⟨Z155,(R (R Z4899 u60 60) u124 124),Z155,Z155⟩,⟨(R u28 Z988 28),Z6789,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u7 Z1995 7),(R u119 Z2914 119)⟩,⟨⟨(R u1 Z389 1),(R (R Z5266 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),Z7141,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2216,Z3341⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5557 u60 60) u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u94 Z1475 94),Z7441,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2440,Z3611⟩,⟨⟨Z797,(R (R Z5816 u60 60) u124 124),Z797,Z797⟩,Z1758,(R u119 Z2646 119),Z3837⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4991 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1046 u5 5),Z6886,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2058,(R u57 Z2947 57)⟩,⟨⟨Z467,(R (R Z5352 u36 36) u100 100),Z467,Z467⟩,⟨(R u57 Z1242 57),(R (R Z7204 u75 75) u82 82),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2249,Z3390⟩,⟨⟨Z644,(R (R Z5667 u36 36) u100 100),Z644,Z644⟩,⟨(R u32 Z1554 32),(R Z7510 u82 82),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2475 u46 46) u64 64),Z3670⟩,⟨⟨(R Z859 u82 82),(R (R Z5868 u60 60) u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,(R (R Z1813 u67 67) u100 100),(R (R Z2690 u36 36) u60 60),Z3882⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5054 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z6906 u75 75),Z1079,Z1079⟩,(R u57 Z2097 57),(R u57 Z3032 57)⟩,⟨⟨Z491,Z5396,Z491,Z491⟩,⟨(R u28 Z1302 28),(R Z7283 u75 75),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2318 u46 46),Z3458⟩,⟨⟨Z680,(R (R (R (R Z5696 u36 36) u60 60) u100 100) u124 124),Z680,Z680⟩,⟨(R Z1604 u96 96),Z7599,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨(R Z943 u3 3),Z6305,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1908,(R u119 Z2761 119),(R (R Z4782 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4798,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z6435,Z950,Z950⟩,(R Z1921 u69 69),(R u119 Z2854 119)⟩,⟨⟨(R u71 Z322 71),(R (R Z5071 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6930,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2119 121),(R u121 Z3057 121)⟩,⟨⟨(R Z514 u3 3),(R (R Z5410 u60 60) u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u28 Z1342 28),Z7303,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2336,Z3498⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5703 u36 36) u60 60) u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7654,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2541 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z6720,Z977,Z977⟩,(R (R Z1971 u110 110) u118 118),(R u119 Z2875 119)⟩,⟨⟨(R u71 Z362 71),(R (R Z5185 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z7038 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2183 u110 110) u122 122),(R u119 Z3257 119)⟩,⟨⟨(R u28 Z563 28),(R (R Z5501 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7388,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2428,Z3569⟩,⟨⟨Z758,(R (R Z5777 u60 60) u124 124),Z758,Z758⟩,⟨Z1712,Z7783,Z1712,Z1712⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3801⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4914,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1006,(R Z6804 u82 82),Z1006,Z1006⟩,(R u71 Z2016 71),(R u57 Z2936 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5301 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1220,Z7163,Z1220,Z1220⟩,Z2226,Z3357⟩,⟨⟨Z609,(R (R Z5575 u60 60) u124 124),Z609,Z609⟩,⟨Z1487,Z7464,Z1487,Z1487⟩,Z2448,Z3620⟩,⟨⟨(R Z808 u96 96),(R (R Z5835 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1763,(R u119 Z2656 119),Z3866⟩⟩,⟨⟨⟨Z291,(R (R Z5010 u60 60) u124 124),Z291,Z291⟩,⟨Z1060,Z6892,Z1060,Z1060⟩,Z2072,(R u121 Z2961 121)⟩,⟨⟨Z477,(R (R Z5359 u36 36) u100 100),Z477,Z477⟩,⟨(R u121 Z1270 121),(R Z7227 u75 75),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2275,Z3428⟩,⟨⟨(R Z651 u69 69),(R (R Z5675 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1579,(R Z7520 u82 82),Z1579,Z1579⟩,Z2487,Z3691⟩,⟨⟨Z887,Z6031,Z887,Z887⟩,Z1871,(R (R Z2713 u100 100) u124 124),Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4816,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z961,Z6513,Z961,Z961⟩,Z1925,(R u119 Z2859 119)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5111,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z6948 u82 82),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,(R u121 Z2126 121),(R Z3069 u124 124)⟩,⟨⟨(R Z519 u3 3),(R (R Z5417 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1349 28),Z7321,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2345 u110 110) u125 125),Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5715 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z7674,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R Z6753 u75 75),(R u28 Z981 28),(R u28 Z981 28)⟩,(R (R Z1976 u110 110) u118 118),Z2897⟩,⟨⟨(R u71 Z366 71),(R (R Z5206 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z7071,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R (R Z2188 u110 110) u122 122),Z3319⟩,⟨⟨Z583,(R (R Z5521 u36 36) u100 100),Z583,Z583⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z7400 u82 82),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2432,Z3589⟩,⟨⟨(R u32 Z774 32),(R (R Z5788 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1735 u36 36),Z7806,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2613,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4944,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1019 u82 82),Z6834,(R Z1019 u82 82),(R Z1019 u82 82)⟩,(R u119 (R u71 Z2022 71) 119),(R u57 Z2940 57)⟩,⟨⟨Z440,(R (R Z5312 u60 60) u124 124),Z440,Z440⟩,⟨(R Z1229 u96 96),(R Z7177 u75 75),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2238 u75 75),Z3375⟩,⟨⟨Z629,(R (R Z5586 u60 60) u124 124),Z629,Z629⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7479,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2452,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z5848 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1787 u3 3) u36 36),Z2663,Z3875⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5027 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),Z6896,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2079 u100 100),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z482,Z5376,Z482,Z482⟩,⟨(R u121 Z1277 121),(R Z7244 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2291 u124 124),Z3447⟩,⟨⟨Z657,(R (R Z5682 u36 36) u100 100),Z657,Z657⟩,⟨Z1595,(R Z7553 u82 82),Z1595,Z1595⟩,(R (R Z2503 u110 110) u128 128),Z3710⟩,⟨⟨Z924,Z6087,Z924,Z924⟩,(R Z1897 u5 5),(R (R Z2718 u100 100) u124 124),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4840 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u67 67),Z6639,(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z1945 u46 46) u54 54),(R u119 Z2864 119)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5136 u36 36) u60 60) u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z6978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2151,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z550,(R (R (R (R Z5452 u36 36) u60 60) u100 100) u124 124),Z550,Z550⟩,⟨(R (R Z1388 u75 75) u92 92),Z7349,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2402,Z3521⟩,⟨⟨(R u7 Z725 7),(R (R Z5741 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4888,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z985 28),Z6775,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u7 Z1986 7),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5252 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1193 32),Z7103,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2196,Z3325⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5531 u36 36) u100 100),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1470 u30 30),Z7419,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2437,Z3595⟩,⟨⟨Z788,(R (R Z5809 u60 60) u124 124),Z788,Z788⟩,⟨Z1755,Z7846,Z1755,Z1755⟩,Z2642,Z3829⟩⟩,⟨⟨⟨Z247,(R (R Z4964 u60 60) u124 124),Z247,Z247⟩,⟨Z1023,Z6878,Z1023,Z1023⟩,(R Z2053 u36 36),(R u57 Z2944 57)⟩,⟨⟨Z456,Z5330,Z456,Z456⟩,⟨(R Z1234 u96 96),(R Z7193 u75 75),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2242,Z3385⟩,⟨⟨Z637,(R (R Z5662 u36 36) u100 100),Z637,Z637⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7499 u82 82),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2461,Z3651⟩,⟨⟨(R u65 Z853 65),(R (R Z5858 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1791 u3 3),Z2673,Z3879⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5049 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),(R Z6901 u75 75),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2086 57),(R u57 Z3029 57)⟩,⟨⟨Z488,(R (R Z5388 u60 60) u124 124),Z488,Z488⟩,⟨Z1288,(R Z7267 u75 75),Z1288,Z1288⟩,Z2295,Z3454⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5691 u36 36) u60 60) u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1601 u96 96),Z7572,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2507,Z3732⟩,⟨⟨(R Z940 u3 3),Z6233,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1902,(R Z2744 u54 54),Z4774⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4857 u60 60) u124 124),Z35,Z35⟩,⟨Z973,Z6695,Z973,Z973⟩,Z1951,(R u119 Z2869 119)⟩,⟨⟨(R u7 Z342 7),(R (R Z5163 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z7005,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2162 u46 46),(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u28 Z554 28),(R (R Z5479 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1392 u75 75) u92 92),Z7372,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2423,Z3534⟩,⟨⟨(R u71 Z745 71),(R (R Z5752 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z7727,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2582 u54 54),Z3783⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4900,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z989,(R Z6793 u82 82),Z989,Z989⟩,(R u71 Z2007 71),Z2923⟩,⟨⟨(R u1 Z392 1),(R (R Z5275 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,Z7148,Z1205,Z1205⟩,Z2217,Z3351⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5562,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u94 Z1476 94),Z7442,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2441,Z3613⟩,⟨⟨Z799,(R (R Z5821 u60 60) u124 124),Z799,Z799⟩,(R Z1759 u100 100),Z2649,Z3840⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4992 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1049 u5 5),(R Z6887 u82 82),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2059,(R u57 Z2948 57)⟩,⟨⟨Z469,(R (R Z5353 u36 36) u100 100),Z469,Z469⟩,⟨(R u57 Z1244 57),(R (R Z7210 u75 75) u82 82),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2255,Z3422⟩,⟨⟨(R Z646 u69 69),(R (R Z5668 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1556 32),(R Z7514 u82 82),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R (R Z2477 u46 46) u64 64),Z3675⟩,⟨⟨Z877,(R (R Z5869 u60 60) u124 124),Z877,Z877⟩,(R (R Z1814 u67 67) u100 100),Z2693,Z3883⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5056 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z6913 u75 75),Z1082,Z1082⟩,(R u57 Z2099 57),(R u57 Z3033 57)⟩,⟨⟨Z492,Z5397,Z492,Z492⟩,⟨(R Z1313 u30 30),(R Z7287 u75 75),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R Z2319 u46 46),Z3469⟩,⟨⟨Z689,(R (R Z5697 u36 36) u100 100),Z689,Z689⟩,⟨Z1605,Z7607,Z1605,Z1605⟩,(R u57 Z2521 57),Z3738⟩,⟨⟨Z944,Z6313,Z944,Z944⟩,Z1911,Z2764,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z6477,Z952,Z952⟩,(R Z1922 u69 69),(R u119 Z2855 119)⟩,⟨⟨(R u71 Z330 71),(R (R Z5086 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1104 94),Z6935,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u121 Z2121 121),(R u121 Z3058 121)⟩,⟨⟨(R Z515 u3 3),(R (R Z5413 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u28 Z1346 28),(R Z7309 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2339,Z3500⟩,⟨⟨(R u7 Z710 7),(R (R Z5704 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7656,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2542 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4869,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z978 28),Z6744,(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z1973 u118 118),(R u119 Z2876 119)⟩,⟨⟨(R u71 Z363 71),(R (R Z5188 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z7049 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2185 u110 110) u122 122),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z564,(R (R Z5504 u60 60) u124 124),Z564,Z564⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7390,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2429,Z3570⟩,⟨⟨(R u32 Z770 32),(R (R Z5781 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1720,Z7787,Z1720,Z1720⟩,(R (R Z2610 u82 82) u122 122),Z3803⟩⟩,⟨⟨⟨Z181,(R (R Z4919 u60 60) u124 124),Z181,Z181⟩,⟨Z1015,Z6807,Z1015,Z1015⟩,(R u71 Z2018 71),(R u57 Z2937 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5305 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1221,Z7164,Z1221,Z1221⟩,Z2232,Z3359⟩,⟨⟨(R Z620 u5 5),(R (R Z5579 u60 60) u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1490,Z7466,Z1490,Z1490⟩,Z2449,Z3632⟩,⟨⟨(R Z809 u96 96),(R (R Z5837 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,(R Z1764 u100 100),(R u119 Z2657 119),Z3868⟩⟩,⟨⟨⟨Z292,Z5013,Z292,Z292⟩,⟨Z1062,Z6893,Z1062,Z1062⟩,Z2076,(R u121 Z2962 121)⟩,⟨⟨Z479,(R (R (R (R Z5361 u36 36) u60 60) u100 100) u124 124),Z479,Z479⟩,⟨(R u121 Z1271 121),(R Z7232 u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2281,Z3430⟩,⟨⟨Z652,(R (R (R (R Z5678 u36 36) u60 60) u100 100) u124 124),Z652,Z652⟩,⟨Z1590,(R Z7535 u82 82),Z1590,Z1590⟩,Z2489,Z3696⟩,⟨⟨Z888,Z6041,Z888,Z888⟩,Z1873,(R Z2714 u124 124),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4824 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u67 67),Z6587,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1928,(R u119 Z2860 119)⟩,⟨⟨Z334,(R (R Z5113 u60 60) u124 124),Z334,Z334⟩,⟨Z1129,(R Z6955 u82 82),Z1129,Z1129⟩,(R u121 Z2128 121),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z546,(R (R Z5429 u60 60) u124 124),Z546,Z546⟩,⟨Z1358,Z7328,Z1358,Z1358⟩,(R (R Z2346 u110 110) u125 125),Z3506⟩,⟨⟨(R u7 Z720 7),(R (R Z5723 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z7682,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2550 121),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4881 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z6760 u75 75),Z982,Z982⟩,Z1977,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5220 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z7073,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2189,Z3321⟩,⟨⟨Z585,(R (R Z5522 u36 36) u100 100),Z585,Z585⟩,⟨Z1447,(R Z7407 u82 82),Z1447,Z1447⟩,Z2433,Z3591⟩,⟨⟨(R u32 Z777 32),(R (R Z5794 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,Z7808,Z1743,Z1743⟩,Z2623,Z3826⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4946,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z1020 u82 82) u92 92),Z6835,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u119 (R u71 Z2023 71) 119),(R u57 Z2941 57)⟩,⟨⟨Z450,(R (R Z5315 u36 36) u100 100),Z450,Z450⟩,⟨(R Z1230 u96 96),(R Z7179 u75 75),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2239 u75 75),Z3378⟩,⟨⟨Z631,(R (R Z5655 u36 36) u100 100),Z631,Z631⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7483,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2453,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R Z5850 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1788 u3 3) u36 36),Z2666,Z3876⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5034 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),Z6897,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z2081 u100 100),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z484,(R (R Z5380 u60 60) u124 124),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z7259 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2292 u100 100) u124 124),Z3449⟩,⟨⟨Z663,(R (R Z5684 u36 36) u100 100),Z663,Z663⟩,⟨Z1597,(R Z7558 u82 82),Z1597,Z1597⟩,(R (R Z2504 u110 110) u128 128),Z3713⟩,⟨⟨Z926,Z6155,Z926,Z926⟩,Z1898,Z2719,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4843 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z6659,Z970,Z970⟩,(R (R Z1948 u46 46) u54 54),(R u119 Z2865 119)⟩,⟨⟨(R u7 Z339 7),(R (R Z5146 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z6980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2157 u46 46),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z551,Z5458,Z551,Z551⟩,⟨(R Z1389 u92 92),Z7351,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2404,Z3524⟩,⟨⟨(R u71 Z733 71),(R (R Z5745 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z7719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2563,Z3778⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4892 u60 60) u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z986,(R Z6779 u82 82),Z986,Z986⟩,(R u7 Z1990 7),(R u119 Z2910 119)⟩,⟨⟨Z386,(R (R Z5253 u36 36) u100 100),Z386,Z386⟩,⟨Z1195,Z7114,Z1195,Z1195⟩,Z2198,Z3326⟩,⟨⟨(R Z594 u75 75),(R (R Z5540 u60 60) u124 124),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1471 u30 30),Z7430,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2438,Z3596⟩,⟨⟨Z791,(R (R Z5812 u60 60) u124 124),Z791,Z791⟩,Z1756,Z2643,Z3830⟩⟩,⟨⟨⟨Z267,Z4969,Z267,Z267⟩,⟨Z1032,(R Z6884 u75 75),Z1032,Z1032⟩,Z2054,(R u57 Z2945 57)⟩,⟨⟨Z459,(R (R Z5338 u60 60) u124 124),Z459,Z459⟩,⟨Z1235,(R Z7198 u75 75),Z1235,Z1235⟩,Z2243,Z3386⟩,⟨⟨Z638,(R (R Z5664 u36 36) u100 100),Z638,Z638⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7504 u82 82),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2463,Z3661⟩,⟨⟨(R u65 Z854 65),(R (R Z5862 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1802,Z2679,Z3880⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5052 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z6903 u75 75) u82 82),Z1076,Z1076⟩,(R u57 Z2089 57),(R u57 Z3030 57)⟩,⟨⟨Z489,Z5391,Z489,Z489⟩,⟨(R u28 Z1290 28),(R Z7270 u75 75),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2310,Z3455⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5692 u36 36) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1602 u96 96),Z7579,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨(R Z941 u3 3),Z6257,(R Z941 u3 3),(R Z941 u3 3)⟩,Z1903,(R u119 Z2757 119),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,Z6713,Z974,Z974⟩,Z1954,(R u119 Z2872 119)⟩,⟨⟨(R u7 Z343 7),(R (R Z5170 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z7010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2166,(R Z3234 u64 64)⟩,⟨⟨Z555,(R (R Z5486 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1393 u75 75),Z7375,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2424,Z3545⟩,⟨⟨(R u71 Z746 71),(R (R Z5759 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z7728,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2585 u54 54),Z3786⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4901 u60 60) u124 124),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u28 Z990 28),(R Z6794 u82 82),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2010 71),(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5283 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,Z7154,Z1209,Z1209⟩,Z2220,Z3352⟩,⟨⟨(R Z598 u92 92),(R (R Z5564 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u94 Z1478 94),Z7456,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2443,Z3614⟩,⟨⟨Z802,(R (R Z5826 u60 60) u124 124),Z802,Z802⟩,(R Z1760 u100 100),(R u119 Z2651 119),Z3841⟩⟩,⟨⟨⟨Z286,(R (R Z4996 u36 36) u100 100),Z286,Z286⟩,⟨Z1054,Z6888,Z1054,Z1054⟩,Z2064,(R u121 Z2955 121)⟩,⟨⟨Z470,(R (R Z5354 u36 36) u100 100),Z470,Z470⟩,⟨(R u57 Z1245 57),(R (R Z7211 u75 75) u82 82),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2267 u36 36) u60 60),Z3424⟩,⟨⟨(R Z647 u69 69),(R (R Z5669 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 Z1557 32),(R Z7515 u82 82),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2478 u46 46) u64 64),Z3677⟩,⟨⟨Z882,(R (R Z5871 u60 60) u124 124),Z882,Z882⟩,(R (R Z1815 u67 67) u100 100),Z2696,Z3884⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5061 u36 36) u100 100),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1088,Z6921,Z1088,Z1088⟩,(R u121 Z2112 121),(R u57 Z3034 57)⟩,⟨⟨Z499,(R (R Z5401 u60 60) u124 124),Z499,Z499⟩,⟨(R u94 Z1320 94),(R Z7293 u82 82),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R Z2320 u46 46),Z3470⟩,⟨⟨(R u94 Z692 94),(R (R Z5699 u36 36) u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7610,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2522 57),Z3739⟩,⟨⟨Z945,Z6333,Z945,Z945⟩,Z1914,(R (R Z2770 u118 118) u125 125),Z4785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28613 ok28613)
