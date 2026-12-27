import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 475143) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 9150611975841031946284) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 972881979022753814) (lf 2040053) (lf 2040053))) (node (node (lf 112160656171140) (lf 963853889181499416) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695672361) (lf 7822338321638029361206) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 1130517866417356832) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 7453340379872779288612) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 8855392004271011168284) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 14362329174) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 6272523563778688778248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473717)) (node (node (lf 6936696433977169445004) (lf 112158642372648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277897) (lf 8855446078252865290324) (lf 13356277897) (lf 13356277897)) (node (lf 59930564976683) (lf 7010555458514021908492) (lf 59930564976683) (lf 59930564976683)) (lf 3424615))) (node (node (node (lf 1597603) (lf 116554273030155) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 1130507969470382092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 1071944682579427354) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 918820090991149084) (lf 3288604689) (lf 3288604689)) (node (lf 4094074931) (lf 9150611981338590085174) (lf 4094074931) (lf 4094074931)) (node (lf 52232909905947) (lf 1130517866820010022) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7453277332776530870314) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 1008892086894460956) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 131956697071716) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 6493992579054663139336) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195205)) (node (node (lf 18144022470681) (lf 125351439925288) (lf 18144022470681) (lf 18144022470681)) (node (lf 58829979639883) (lf 1026938371241181270) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 130851815997460) (lf 7315693613) (lf 7315693613)) (lf 3473779))) (node (node (node (lf 10000375941) (lf 10200875032) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 963869282344288308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 137999044263958) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007677) (lf 1071975468905463834) (lf 1007677) (lf 1007677))) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 4228309015) (lf 7114276922) (lf 4228309015) (lf 4228309015)) (node (lf 6241820749) (lf 936845487368699952) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 8191327243009885143088) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 100059450884136) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 9150539935839179931724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13134604253569890156580) (lf 5903624713299868942348) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391829)) (node (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 126452293746778) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177905) (lf 1071971070456234004) (lf 16175177905) (lf 16175177905)) (lf 3506557))) (node (node (node (lf 10268778629) (lf 10201022488) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486564) (lf 9150666023434607001652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 7969876233336327274528) (lf 1941693) (lf 1941693))) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120623145) (lf 117661971955796) (lf 8120623145) (lf 8120623145)) (node (lf 69825364451415) (lf 138004682801220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 1071967775276744774) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069837) (lf 14362001448) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747289221) (lf 1035940071595622476) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 855760899175268364) (lf 16577781927) (lf 16577781927)) (lf 3211615)) (node (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 792724797103849494) (lf 2007251) (lf 2007251)) (lf 94560953106443)))) (node (node (node (node (lf 155659) (lf 14362001419) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 1116987274044571692) (lf 15503646887) (lf 15503646887)) (node (lf 6107586579) (lf 1130525561388253192) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 130855037599766) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 963853891597418520) (lf 139275) (lf 139275)) (node (lf 1369155862660448272) (lf 8855355989767643299894) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709622493337) (lf 1130494776941264932) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 7010555472807673069606) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 8265105201110486532124) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074909) (lf 868442) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 7010429355525432049672) (lf 123710025179345) (lf 123710025179345)) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 1026937269984591912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630345) (lf 9150621005030519259220) (lf 1630345) (lf 1630345)) (node (lf 13355992207901063725098) (lf 1071965572361142284) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 123151745499147) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 136351522422836) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510599237781) (lf 1130525561656688652) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 7453232287984164061210) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1116978477548240924) (lf 1543675923) (lf 1543675923)) (node (lf 4094074901) (lf 737338) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357961242) (lf 1130500274902138922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 1071965574374408234) (lf 3326223) (lf 3326223))) (node (node (lf 2214797321) (lf 11543085096) (lf 2214797321) (lf 2214797321)) (node (lf 5033746499) (lf 131956831289446) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7010510420318724866056) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 10625473221738958618640) (lf 126452293746728) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13691871426) (lf 1117010363385987158) (lf 13691871426) (lf 13691871426)) (node (lf 16175177901) (lf 7453223277486374420500) (lf 16175177901) (lf 16175177901)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 1035911484024356888) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1008905279020679220) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 138000118136854) (lf 122610110881991) (lf 122610110881991)) (node (lf 761917) (lf 7453232291282698944544) (lf 761917) (lf 761917))) (node (node (lf 46732801187861) (lf 7822239228152575868956) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 125352782102586) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 130853695823920) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7674737351848366751806) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 963870381587218472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 1080976068271882316) (lf 14295802051) (lf 14295802051)) (node (lf 15906676901) (lf 7010429357724455305228) (lf 15906676901) (lf 15906676901)) (lf 3539285)) (node (node (lf 12013838499) (lf 918828887084318764) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 136347898544218) (lf 130305886871693) (lf 130305886871693)) (node (lf 958563) (lf 972862187813158934) (lf 958563) (lf 958563)) (lf 3408255))) (node (node (node (lf 352267) (lf 10201284632) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 100062672142390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332377) (lf 1130512368456482842) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884832141406) (lf 1071971071261540384) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 99516339626117) (lf 131951865233436) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606745) (lf 126458065109076) (lf 8120606745) (lf 8120606745)) (node (lf 15034212566) (lf 138004682817606) (lf 15034212566) (lf 15034212566)) (node (lf 3375405) (lf 1071971074080112714) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663781805736230924) (lf 15435874344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150666036628746534988) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 7305604284502109274124) (lf 16711999717) (lf 16711999717)) (lf 3375457)) (node (node (lf 125906229502117) (lf 918828889097732140) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 138001997799494) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 909818389160312854) (lf 2023603) (lf 2023603)) (lf 131948911853579)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 98962086772788) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134467) (lf 720652914045222924) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 999913472794427414) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593097067841011718) (lf 9150593950447406153752) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 3959857203) (lf 8855392018564662329398) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 138004682539044) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 7231979452087373643814) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 85769021243420) (lf 18143619768329) (lf 18143619768329)) (node (lf 12684992669) (lf 125359358771296) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961569) (lf 792708304429301768) (lf 123709890961569) (lf 123709890961569)) (lf 3522875)) (node (node (lf 4228128799) (lf 1026938369496236072) (lf 4228128799) (lf 4228128799)) (node (lf 14564237449) (lf 1035945568885227606) (lf 14564237449) (lf 14564237449)) (node (lf 7584194667) (lf 7969930265536739541004) (lf 7584194667) (lf 7584194667)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 125351439925259) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8855355988668131672116) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 1130494775867523092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956299993) (lf 1071950180137648154) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3422773267) (lf 8264916049926136627228) (lf 3422773267) (lf 3422773267)) (node (lf 103915996881045) (lf 868410) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 1130514568553513002) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 7231979457584931782704) (lf 3326229) (lf 3326229))) (node (node (lf 88520954912905) (lf 1026915279751708712) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624729795) (lf 16643981418) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 123705863938201) (lf 136347898544168) (lf 123705863938201) (lf 123705863938201)) (node (lf 1663170) (lf 1026943867054456922) (lf 1663170) (lf 1663170)) (node (lf 16108085478) (lf 7969741118750436147220) (lf 16108085478) (lf 16108085478)) (lf 3506553))) (node (node (node (lf 188423) (lf 83571339755544) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 8412724202890844700724) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568621101266) (lf 138001997414422) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056413) (lf 7305703374689027883040) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 10469457948) (lf 86321931657363) (lf 86321931657363)) (node (lf 135252682399922) (lf 13690945612) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 7969930293024530235454) (lf 3244321) (lf 3244321))) (node (node (lf 10470252690) (lf 100064014286888) (lf 10470252690) (lf 10470252690)) (node (lf 125908377182403) (lf 1008918473831350348) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 7674512144379207122956) (lf 56631493189671) (lf 56631493189671)) (lf 3277145)) (node (node (lf 15235080355) (lf 112161729380396) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 1117015860944126048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007715) (lf 936836688792256534) (lf 1007715) (lf 1007715)) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 10201415704) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958065) (lf 12214550582) (lf 1958065) (lf 1958065)) (node (lf 12691900407449987481624) (lf 999883787524096026) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249018081) (lf 7010510435711887654948) (lf 17249018081) (lf 17249018081))) (node (node (lf 7822122132367603810436) (lf 8412634117704157593628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638710399019) (lf 14228111444) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827030) (lf 138004682850378) (lf 1827030) (lf 1827030)) (lf 3522861)) (node (node (lf 86322065875085) (lf 1032232) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 8486466160781729382484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040039) (lf 7969714092754625363980) (lf 2040039) (lf 2040039)) (lf 3539297)) (node (node (lf 1026919682631049378) (lf 954857686116761644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 101553901350691461298487312) (lf 1130480481410842632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 792726996127137814) (lf 1859795) (lf 1859795)) (lf 94564040146955)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 116560312827956) (lf 3288670245) (lf 3288670245)) (node (lf 48933972369429) (lf 1130496974353940492) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 130856782643222) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1116976278525526040) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1026920777310224438) (lf 12148170899) (lf 12148170899)) (node (lf 9150593986187843240088) (lf 1103486373450989606) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3178765) (lf 8191210143922015158310) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 8486511165991677591580) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179320012849182) (lf 136354475212896) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9445746397716005191888) (lf 7010483398720960593928) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309887)) (node (node (lf 4228112407) (lf 136347495645224) (lf 4228112407) (lf 4228112407)) (node (lf 1777801) (lf 8412724221582542372950) (lf 1777801) (lf 1777801)) (node (lf 7584194661) (lf 720657306387398676) (lf 7584194661) (lf 7584194661)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 8412670159695316156468) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232775721043) (lf 1130512368053829652) (lf 52232775721043) (lf 52232775721043)) (node (lf 1007723) (lf 7453367395972985421850) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 7822230220953321111580) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 112156226453562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241869853) (lf 138004682588202) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 7969885249331675054128) (lf 3277079) (lf 3277079))) (node (node (lf 118757994471572) (lf 98962086723624) (lf 118757994471572) (lf 118757994471572)) (node (lf 55531042021443) (lf 16644030584) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 123156108116120) (lf 9150395803058917769260) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388921869) (lf 1117015860944044122) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 7969786154746709934100) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 98966247473176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 8855464075059188760628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 138003608223766) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 7674701306558673305632) (lf 2105533) (lf 2105533))) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421737) (lf 13691076684) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701915) (lf 138004682752062) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 1071978769856315454) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 136347495383080) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 8486529206778466173004) (lf 15369674949) (lf 15369674949)) (node (lf 15504007367) (lf 693631310174011404) (lf 15504007367) (lf 15504007367)) (lf 3440987)) (node (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 1080989262411546724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 747687700647411734) (lf 679987) (lf 679987)) (lf 954846689523597323))) (node (node (node (lf 95118293049477) (lf 7896161310237346398232) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564839) (lf 12214681654) (lf 1564839) (lf 1564839)) (node (lf 119311441764505) (lf 1130496975696117792) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 9150503880653881835548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558541550665770) (lf 126458199326806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018337) (lf 138004683014238) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 121506840682645) (lf 1008918473160097832) (lf 121506840682645) (lf 121506840682645)) (node (lf 126458200121538) (lf 1080980466318393428) (lf 126458200121538) (lf 126458200121538)) (node (lf 2040049) (lf 7010510422517748121612) (lf 2040049) (lf 2040049)) (lf 3457381)) (node (node (lf 1368103) (lf 1116987273641672748) (lf 1368103) (lf 1368103)) (node (lf 132506252353741) (lf 1130491476527284232) (lf 132506252353741) (lf 132506252353741)) (node (lf 991349) (lf 130853695258646) (lf 991349) (lf 991349)) (lf 12080021515))))) (node (node (node (node (node (lf 155653) (lf 475147) (lf 155653) (lf 155653)) (node (lf 10847144912192706764806) (lf 1080958476085968940) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 999903577189629974) (lf 2007269) (lf 2007269))) (node (node (lf 112161729912964) (lf 8265105198911463276568) (lf 112161729912964) (lf 112161729912964)) (node (lf 1369121227708629008) (lf 918834385582129206) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564384921) (lf 1130522264463933472) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 7969849213937586257956) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 9150539909450900865052) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124077) (lf 15033172058) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517664) (lf 6493884492663606050824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522869)) (node (node (lf 8117288054694580748428) (lf 963886874261880872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564335815) (lf 9150593983432754987092) (lf 14564335815) (lf 14564335815)) (node (lf 58830516477995) (lf 7453277316283856453644) (lf 58830516477995) (lf 58830516477995)) (lf 3457383))) (node (node (node (lf 106663500726404) (lf 116555346771979) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 1130512367516958732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 7453223280784909303834) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 954848888546983964) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 13690830906) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1071961176327831594) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 1026906485403975708) (lf 1677893641) (lf 1677893641)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 7453223270889304653832) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227973)) (node (node (lf 18143888220177) (lf 1080989262411497512) (lf 18143888220177) (lf 18143888220177)) (node (lf 58829979607107) (lf 1035945569153761366) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 7453178241490100633620) (lf 7315497005) (lf 7315497005)) (lf 3539315))) (node (node (node (lf 11074117765) (lf 954846689523728408) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 8265105214304626065460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641372183) (lf 137999446966294) (lf 52232641372183) (lf 52232641372183)) (node (lf 958525) (lf 7453223284083444187168) (lf 958525) (lf 958525))) (node (node (lf 29139004497941) (lf 9150395794262824747036) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691307031) (lf 131948912263226) (lf 3691307031) (lf 3691307031)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 1071975470381858864) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 12214255656) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953940565910645915652) (lf 954875279644983372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 107598678076771388835266596) (lf 6124985642184786214924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 3422904355) (lf 819749697295401004) (lf 3422904355) (lf 3422904355)) (node (lf 100344827939107644646129676) (lf 136347495776346) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248952529) (lf 1071975468502810644) (lf 17248952529) (lf 17248952529)) (lf 3539325))) (node (node (node (lf 10201669764) (lf 112160387203096) (lf 10201669764) (lf 10201669764)) (node (lf 8707655931444491223180) (lf 12214288438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 1130500273828397082) (lf 53332287348761) (lf 53332287348761)) (node (lf 1810621) (lf 1071964474191675424) (lf 1810621) (lf 1810621))) (node (node (lf 99516071190661) (lf 125354795368476) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120623129) (lf 14227816532) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451407) (lf 1130514570432561222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 7969930297422576746566) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 737320) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 909804095509020684) (lf 15503777959) (lf 15503777959)) (lf 3244383)) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 1117019159881777254) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 855775192826560534) (lf 2056439) (lf 2056439)) (lf 327687)))) (node (node (node (node (lf 286731) (lf 737291) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 100067638165556) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430150867) (lf 138004682309640) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 972886377069330454) (lf 8523817079) (lf 8523817079))) (node (node (lf 253963) (lf 1008889885857890328) (lf 253963) (lf 253963)) (node (lf 16107577516) (lf 954863182601158710) (lf 16107577516) (lf 16107577516)) (node (lf 16711885013) (lf 1130496975964553252) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 963856090620674076) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 16107044954) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179297) (lf 7969660047360073564168) (lf 123710025179297) (lf 123710025179297)) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 1117009263874179112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1712325) (lf 1080980466318524500) (lf 1712325) (lf 1712325)) (node (lf 109412288167125515646877738) (lf 7969903243938975268876) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 7114276875) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 12080627764) (lf 11611234467) (lf 11611234467)) (node (lf 121510330671253) (lf 138004682342412) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147481) (lf 7969741122048971030554) (lf 8121147481) (lf 8121147481))) (node (node (lf 1812111379) (lf 85770363011100) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 15033172026) (lf 3557072917) (lf 3557072917)) (node (lf 104576584825608357357895706) (lf 1130507971483648042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 7969903260431649685546) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233353) (lf 918828887084204072) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570650179) (lf 136354877866086) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 87046200935750735069642768) (lf 131948912394280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13691871426) (lf 117656200757334) (lf 13691871426) (lf 13691871426)) (node (lf 15906676941) (lf 7969732111551181389844) (lf 15906676941) (lf 15906676941)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 83569997578264) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1026919677798596660) (lf 130304007577771) (lf 130304007577771)) (node (lf 122609976631495) (lf 138000520839190) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020074998952721350716) (lf 7969741125347505913888) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 83417800140907063963435012) (lf 819740900128636956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65425170161703) (lf 136347898544186) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101304989) (lf 138004682637360) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7969885257028256448574) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 100061598367784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 1117004865827717196) (lf 15369543875) (lf 15369543875)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 15235063971) (lf 94564040261676) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 1026943868799320160) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007735) (lf 130852218683414) (lf 1007735) (lf 1007735)) (lf 3441023))) (node (node (node (lf 614411) (lf 123155503644696) (lf 614411) (lf 614411)) (node (lf 1450155) (lf 112162400469046) (lf 1450155) (lf 1450155)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884832141374) (lf 8191327234213792120864) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 117110136348821) (lf 136349911810076) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120508441) (lf 14227947604) (lf 8120508441) (lf 8120508441)) (node (lf 15034212566) (lf 1130517869235929162) (lf 15034212566) (lf 15034212566)) (node (lf 3440941) (lf 1071975472529342544) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 868392) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687883331) (lf 1117004866230616140) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892581) (lf 7453178237092054122508) (lf 1892581) (lf 1892581)) (lf 3408225)) (node (node (lf 125905692565637) (lf 8855355984270085161004) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192781) (lf 138002266234954) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 936839987327189014) (lf 2056419) (lf 2056419)) (lf 94561892663303)))) (node (node (node (node (lf 548899) (lf 868363) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 1026919677798334516) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 720652914447876108) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 130855843004438) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 1008889887871205400) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 954863185017077814) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 1130496976098770982) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 7305766428382346068006) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 1116978477548650524) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 855758700152012808) (lf 123709890896033) (lf 123709890896033)) (lf 3211583)) (node (node (lf 2080595991) (lf 1117010363385823272) (lf 2080595991) (lf 2080595991)) (node (lf 1613961) (lf 1080981565830021206) (lf 1613961) (lf 1613961)) (node (lf 7315742821) (lf 1071971069919363084) (lf 7315742821) (lf 7315742821)) (lf 3408241))) (node (node (node (lf 2483200005) (lf 1080989262411497483) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 9150503893848021368884) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002017000365523092) (lf 1130496974890811412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284696) (lf 7969786158045244817434) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570256915) (lf 9150359765465805717532) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675319574692) (lf 16107044922) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321755) (lf 1130517867088445482) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394325) (lf 1080958476085461032) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161633475) (lf 1032298) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 10805805208) (lf 98967589650476) (lf 10805805208) (lf 10805805208)) (node (lf 1679437) (lf 1035951066443415642) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7453250299084138692628) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1008905279691817012) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108004270019068102) (lf 138002265882646) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056381) (lf 7969786161343779700768) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190675) (lf 918820090991296540) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252212596902) (lf 123158993305676) (lf 135252212596902) (lf 135252212596902)) (node (lf 1826911) (lf 1130517868430622782) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8191291221909447508030) (lf 3277089) (lf 3277089))) (node (node (lf 1278107) (lf 475176) (lf 1278107) (lf 1278107)) (node (lf 14295867589) (lf 8855446073854818779212) (lf 14295867589) (lf 14295867589)) (node (lf 1612353544697692230) (lf 7969660049559096819724) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3342681)) (node (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 123153758896224) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007699) (lf 972865486348091414) (lf 1007699) (lf 1007699)) (lf 83565568262155))) (node (node (node (lf 80999653353768227677749252) (lf 131951596797976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400999) (lf 123157516910646) (lf 1400999) (lf 1400999)) (node (lf 123709622509781) (lf 1130525562596212762) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248952545) (lf 7453232293481722200100) (lf 17248952545) (lf 17248952545))) (node (node (lf 7822230220957885309074) (lf 8486421093999130017820) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064422427) (lf 14362034262) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 103914386186389) (lf 954875276826345512) (lf 103914386186389) (lf 103914386186389)) (node (lf 14430036163) (lf 9150548947436481200212) (lf 14430036163) (lf 14430036163)) (node (lf 16712081637) (lf 1071944681639903244) (lf 16712081637) (lf 16712081637)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 8855392013067104190508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716473473078771728) (lf 1130484879457419272) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859763) (lf 130853292556310) (lf 1859763) (lf 1859763)) (lf 1026915279751708683)))) (node (node (node (node (lf 1597573) (lf 1032203) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734814781461) (lf 792710508083281932) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 83571340296216) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1116992771199811638) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189211) (lf 1130507971215212582) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 1008892085552283676) (lf 5972893719) (lf 5972893719)) (node (lf 1432213954964701214) (lf 15033417824) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 8302034753247350751392) (lf 7969714090555602108424) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3350935)) (node (node (lf 6375596055) (lf 1026943867054456872) (lf 6375596055) (lf 6375596055)) (node (lf 972891882010476680) (lf 8486511197877514797142) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584194637) (lf 747678904554274836) (lf 7584194637) (lf 7584194637)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 9150287705672744402968) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 1130514567077117972) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007707) (lf 1071965573300666394) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 810733700873879580) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319459988) (lf 117656200593466) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321749) (lf 1130507971886301232) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 1071965574777061424) (lf 3293463) (lf 3293463))) (node (node (lf 118757524668552) (lf 1008905279020367912) (lf 118757524668552) (lf 118757524668552)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520101) (lf 1071953477464621064) (lf 59930162520101) (lf 59930162520101)) (lf 3244369)) (node (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 123153758814298) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 7969849205141493235732) (lf 16175194349) (lf 16175194349)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 810731502924365848) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 1080962874132480052) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 16846274582) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007277) (lf 7969849211738563002400) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421721) (lf 131955086458956) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034719) (lf 1130512371275055172) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 1071965576119238724) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 8456192040) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 1026932872340865100) (lf 14295801989) (lf 14295801989)) (node (lf 15504007335) (lf 738667307118805004) (lf 15504007335) (lf 15504007335)) (lf 3473755)) (node (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898083468) (lf 1117018059967381604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 765702099425329174) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83569997447179))) (node (node (node (lf 112711552835717) (lf 8265096191712208519192) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958055) (lf 131953610063926) (lf 1958055) (lf 1958055)) (node (lf 15101272279) (lf 1130500274231050272) (lf 15101272279) (lf 15101272279)) (node (lf 3195139) (lf 7453277329477995986980) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 918820094346887196) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 14362165334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (lf 3326257)) (node (node (lf 103914654638221) (lf 1026932871938015272) (lf 103914654638221) (lf 103914654638221)) (node (lf 14027382981) (lf 1117009263874228308) (lf 14027382981) (lf 14027382981)) (node (lf 136355549855972) (lf 7453232280287582666764) (lf 136355549855972) (lf 136355549855972)) (lf 3506533)) (node (node (lf 56627600613411) (lf 8412724198492798189612) (lf 56627600613411) (lf 56627600613411)) (node (lf 16175079633) (lf 1130494775062216712) (lf 16175079633) (lf 16175079633)) (node (lf 958565) (lf 882809985133166614) (lf 958565) (lf 958565)) (lf 100059450884103))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 1116987273641803820) (lf 12282290339) (lf 12282290339)) (node (lf 5704933395) (lf 1130517864806744072) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 130854634897430) (lf 2007253) (lf 2007253))) (node (node (lf 112161730035853) (lf 8486466127796380549144) (lf 112161730035853) (lf 112161730035853)) (node (lf 11216124826914660876304) (lf 8265060179407863906358) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136903762043033) (lf 1130525562998865952) (lf 136903762043033) (lf 136903762043033)) (node (lf 3350935) (lf 7969930278730879074340) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 954848891365916700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 15301640282) (lf 4094124061) (lf 4094124061)) (node (lf 12986944727638820388896) (lf 7453115184498247565320) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178809)) (node (node (lf 8117414157133615939732) (lf 116554273030184) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1712327) (lf 1008922873220038740) (lf 1712327) (lf 1712327)) (node (lf 13355992207901063921738) (lf 7969849200743446724620) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3359083))) (node (node (node (lf 1089541) (lf 1080980466318344203) (lf 1089541) (lf 1089541)) (node (lf 10994520700901422022666) (lf 12080463924) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 102762974726246480931749908) (lf 1130514566540247052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 7969732114849716273178) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 85767947091996) (lf 5436219409) (lf 5436219409)) (node (lf 3557187605) (lf 14227767354) (lf 3557187605) (lf 3557187605)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 7453367404769078444074) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 9150666010240467468316) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 15301853284) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (lf 3293509)) (node (node (lf 53328528777241) (lf 125352782102568) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 9150621006130030886998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 7969687075554907602964) (lf 16175177957) (lf 16175177957)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 963853888912687128) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 963869283418030132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 134701314785302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 893021) (lf 7969732118148251156512) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986405399) (lf 136347495645242) (lf 7986405399) (lf 7986405399)) (node (lf 6241755165) (lf 999895882152001584) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1071978768916791344) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 918834384642424872) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940565911115702276) (lf 963882477557563468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 13134604257418382180388) (lf 6272559594774731063308) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473749)) (node (node (lf 11208532131) (lf 8855256905078282829868) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 8456585306) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 720660604922314774) (lf 16174948529) (lf 16174948529)) (lf 3359103))) (node (node (node (lf 106507) (lf 116558433779736) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 918834384642457654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882073) (lf 1130507970409906202) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445858999802391134396) (lf 1071965573703319584) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 117108257235077) (lf 126454307012636) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557105689) (lf 123159530176596) (lf 3557105689) (lf 3557105689)) (node (lf 69825364451359) (lf 1130517868967493702) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 1071971073811677254) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280084) (lf 15033172008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182341) (lf 1080976068272013388) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 130851279126540) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293535)) (node (node (lf 125906229436579) (lf 11543756844) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989323) (lf 136347898544234) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 882796790993436694) (lf 2023651) (lf 2023651)) (lf 327691)))) (node (node (node (node (lf 548875) (lf 15033171979) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 9150404814656219037748) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 130855171833878) (lf 8121147495) (lf 8121147495))) (node (node (lf 647179) (lf 1116976278525394968) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 792723702625468452) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 7969786164642314584102) (lf 3383707) (lf 3383707))) (node (node (lf 1677910037) (lf 1008892084881145884) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 16643981402) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 720650709317632008) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 2214846491) (lf 116556688949288) (lf 2214846491) (lf 2214846491)) (node (lf 14027366537) (lf 9150666041026793046100) (lf 14027366537) (lf 14027366537)) (node (lf 13355992207350703931434) (lf 8191264172823892541452) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 131948912263179) (lf 1409392645) (lf 1409392645)) (node (lf 11544125602) (lf 7822338320538517733428) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834406084) (lf 137998641578004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583256) (lf 7453250302382673575962) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 15301640250) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584816600607743361050) (lf 1130511270018580522) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 8191264189316566958122) (lf 3195157) (lf 3195157))) (node (node (lf 5972959257) (lf 94564040146984) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 15436071014) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7969741112153366380552) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 10625756950164884652048) (lf 136347495776296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1671371) (lf 1080981566769725526) (lf 1671371) (lf 1671371)) (node (lf 15906676909) (lf 7010510426915794632724) (lf 15906676909) (lf 15906676909)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 1080947480969150488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 98963160776756) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061571270) (lf 134702925594646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 7453250305681208459296) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 8264961085922410414108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465887019174) (lf 116561923440716) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832804045) (lf 1130511271360757822) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 8191246185913173721150) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 1008906378532012072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 112158642487372) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 7305577262904345001996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424599)) (node (node (lf 11476983971) (lf 94565114003500) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 9150621011627589025888) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 747685501624123414) (lf 974947) (lf 974947)) (lf 3473791))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 116560447045686) (lf 1450151) (lf 1450151)) (node (lf 66526963769369) (lf 1130517866014703642) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 1071975469308117024) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117110136283269) (lf 10470015004) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058061565976) (lf 131955623329876) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1835231) (lf 1130522267282505802) (lf 1835231) (lf 1835231)) (node (lf 3457325) (lf 1071978771601145944) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 16107044904) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027664488512300269574) (lf 963886874530332756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081639) (lf 7969687071156861091852) (lf 16712081639) (lf 16712081639)) (lf 3490145)) (node (node (lf 125906229436549) (lf 9150503889449974857772) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396644407632502292496) (lf 138003608412254) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 972868784883023894) (lf 2056403) (lf 2056403)) (lf 11543085067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1116991671687921716) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 999917870841004054) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 9150620972045170425880) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8265105215404137693238) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930329) (lf 792724801734443046) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260681) (lf 7453340380972290916390) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 85770363420700) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 15033253984) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 972852292208476168) (lf 141302345441441) (lf 141302345441441)) (lf 3244351)) (node (node (lf 4228112411) (lf 117656200593448) (lf 4228112411) (lf 4228112411)) (node (lf 1777873) (lf 1117010363385856086) (lf 1777873) (lf 1777873)) (node (lf 7315742797) (lf 8191327223218675843084) (lf 7315742797) (lf 7315742797)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 131948912394251) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 7896161325630509187124) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1130500273425743892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 7969849208440028119066) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574676) (lf 16643981370) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241869909) (lf 1130522265135022122) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 7969849220534656024624) (lf 3211543) (lf 3211543))) (node (node (lf 87971199090824) (lf 12080021544) (lf 87971199090824) (lf 87971199090824)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 7010555456314998652936) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 15033704604) (lf 810742496966901804) (lf 15033704604) (lf 15033704604)) (node (lf 44535388921925) (lf 123152416637018) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723697232) (lf 7969759133148945661972) (lf 202317723697232) (lf 202317723697232)) (lf 3219847))) (node (node (node (lf 581639) (lf 774702705905336344) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1008905281033994292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101254) (lf 138002668584982) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105581) (lf 1071953479075233824) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 85767947239452) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252682399910) (lf 125358016593996) (lf 135252682399910) (lf 135252682399910)) (node (lf 53332690034775) (lf 1130522266477199422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 8191327250706466537534) (lf 3227941) (lf 3227941))) (node (node (lf 10470252690) (lf 6040272936) (lf 10470252690) (lf 10470252690)) (node (lf 15369609413) (lf 9150593979034708475980) (lf 15369609413) (lf 15369609413)) (node (lf 1612353544697692198) (lf 8191020978444014092300) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3359067)) (node (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 1080987064327864416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 999887084514967574) (lf 811091) (lf 811091)) (lf 10200743943))) (node (node (node (lf 81000833945388945089052676) (lf 136349643374616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564843) (lf 125356540198966) (lf 1564843) (lf 1564843)) (node (lf 14564384981) (lf 138004682457114) (lf 14564384981) (lf 14564384981)) (node (lf 141303889133792) (lf 7010528450110397169700) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 7822230218758660702340) (lf 918820093004709916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115755) (lf 123159664394326) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690051161) (lf 138004682899536) (lf 53332690051161) (lf 53332690051161)) (lf 3211569)) (node (node (lf 121506572230797) (lf 963882476215304232) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503777987) (lf 1008922871206723668) (lf 15503777987) (lf 15503777987)) (node (lf 1974501) (lf 7010501415318493364236) (lf 1974501) (lf 1974501)) (lf 3391845)) (node (node (lf 1026919682161262724) (lf 954857687458938924) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101206733) (lf 137997836271624) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 855780690384781334) (lf 1728691) (lf 1728691)) (lf 94565113888779)))) (node (node (node (node (lf 1335443) (lf 954875276826345483) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 12080332852) (lf 2751766537) (lf 2751766537)) (node (lf 51133264076821) (lf 792710508485935116) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 7453205266386399789082) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 1116976278928293912) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 1130512369261789222) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 7969930279830390702118) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 8855446047466539712540) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719070832541726) (lf 126459138850916) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9445746397716005191840) (lf 6125057697579801018376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3547567)) (node (node (lf 6375858207) (lf 1117015860944044072) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 855765297221779476) (lf 7584194605) (lf 7584194605)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 774702701744554008) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 9150539922645040398388) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 1130525562193559572) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 7969903251635556663322) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 125351037190202) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 1130512369932877872) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 7969930285327948841008) (lf 3326231) (lf 3326231))) (node (node (lf 118757994471560) (lf 1026919677798285352) (lf 118757994471560) (lf 118757994471560)) (node (lf 55531042021381) (lf 954875278302806092) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604257418382426180) (lf 7969849198544423469064) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673)) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 59928551710733) (lf 1117018059967332442) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194321) (lf 1071961174851436564) (lf 16175194321) (lf 16175194321)) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 9150395792063801491480) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 1116991671688314932) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 1130491477735243802) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 8191210140623480274976) (lf 2007229) (lf 2007229))) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120623157) (lf 136353133035596) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701911) (lf 1130517868833275972) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 1071971073677459524) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 13690830888) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543813) (lf 8855464088253328293964) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 765688905285681164) (lf 16040911047) (lf 16040911047)) (lf 3490139)) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 9150666049822886068324) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 792723697592205334) (lf 2023669) (lf 2023669)) (lf 10469212167))) (node (node (node (lf 112711552966797) (lf 8486457120597125791768) (lf 112711552966797) (lf 112711552966797)) (node (lf 1958079) (lf 136351656640566) (lf 1958079) (lf 1958079)) (node (lf 136904298930391) (lf 1130507970812559392) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 7969786163542802956324) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 8486457122796149047324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555800609) (lf 5682227753418909384712) (lf 53332555800609) (lf 53332555800609)) (lf 3391797)) (node (node (lf 121506840682637) (lf 1080976068271767592) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564253893) (lf 8486511196778003169364) (lf 14564253893) (lf 14564253893)) (node (lf 59930565173323) (lf 7010528436916257636364) (lf 59930565173323) (lf 59930565173323)) (lf 3359079)) (node (node (lf 56628540153895) (lf 1026915280154820652) (lf 56628540153895) (lf 56628540153895)) (node (lf 131956429430988) (lf 1130496974085505032) (lf 131956429430988) (lf 131956429430988)) (node (lf 958549) (lf 891817184522125334) (lf 958549) (lf 958549)) (lf 12214255623))))) (node (node (node (node (node (lf 548869) (lf 14227767307) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 972885277557686294) (lf 2007221) (lf 2007221))) (node (node (lf 918828892453707908) (lf 9150548914451132366872) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369155862660481040) (lf 8412634131997808754742) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15101272277) (lf 138004682506272) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 1071975469576552484) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 963856088204754972) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 15435874394) (lf 4094074925) (lf 4094074925)) (node (lf 123710025212065) (lf 666607513118081032) (lf 123710025212065) (lf 123710025212065)) (lf 3227961)) (node (node (lf 8117414157133615939724) (lf 1008922871206674472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1777863) (lf 1035944469642133588) (lf 1777863) (lf 1777863)) (node (lf 13355992207901063921706) (lf 7453367388276404027404) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3391851))) (node (node (node (lf 872488965) (lf 117654858416139) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 131953475846196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 102762974726248130400518164) (lf 1130517865075179532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 7010510430214329516058) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 4094074917) (lf 14362001466) (lf 4094074917) (lf 4094074917)) (node (lf 104576584825608357357961290) (lf 138004682555430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 1071964474862764074) (lf 3293455) (lf 3293455))) (node (node (lf 5972893717) (lf 1116978477951549468) (lf 5972893717) (lf 5972893717)) (node (lf 5570601027) (lf 15435907174) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 6494001586253917896712) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 53328528777233) (lf 1117019159478976552) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 1035945570495938646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 7969714097152671875092) (lf 16175177933) (lf 16175177933)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1008889885857480728) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 963869284760207412) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 137999849668630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 892989) (lf 7010510433512864399392) (lf 892989) (lf 892989))) (node (node (lf 46732801155093) (lf 7527091322972686172188) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 8456454202) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305045) (lf 1130525564072607792) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1071964476204941374) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 954863182198259752) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 1035940071327088716) (lf 13758931139) (lf 13758931139)) (node (lf 15369789637) (lf 6493920523659648335884) (lf 15369789637) (lf 15369789637)) (lf 3490133)) (node (node (lf 11476967587) (lf 11543199788) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871749) (lf 131949851967578) (lf 130305886871749) (lf 130305886871749)) (node (lf 9445818464107209818288) (lf 855768595756695574) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3383707))) (node (node (node (lf 221195) (lf 117657945423896) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 100061598400566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 1130511268944838682) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 7969903254934091546656) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117110136316053) (lf 10469851164) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606761) (lf 125358553464916) (lf 8120606761) (lf 8120606761)) (node (lf 105784551419033653416149022) (lf 1130525565549002822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 1071975471858253894) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663780156267462668) (lf 15301640232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 1117004865827848268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 6272586616372495335436) (lf 16175128805) (lf 16175128805)) (lf 3318163)) (node (node (lf 99517413499013) (lf 8412634126500250615852) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 138000521404464) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 891803990382395414) (lf 2023635) (lf 2023635)) (lf 125351036780555)))) (node (node (node (node (lf 286739) (lf 15301640203) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 12080070708) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 137998104707084) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 972891874627551254) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 83571340165144) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 8412670160794827784246) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026649) (lf 1130507971080994852) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 1071953479477887014) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 1026906483659063324) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 1032282) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490593) (lf 747672307484508168) (lf 141302345490593) (lf 141302345490593)) (lf 3506491)) (node (node (lf 2214846487) (lf 1008923970718318632) (lf 2214846487) (lf 2214846487)) (node (lf 1777861) (lf 1026938369496268886) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 1071967771384430604) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 123152416636939) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1130491477332590612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018103) (lf 7969759136447480545306) (lf 17249018103) (lf 17249018103))) (node (node (lf 5570224147) (lf 7822194192156302082076) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 15435874362) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 1130512369530224682) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227925) (lf 1071975469979205674) (lf 3227925) (lf 3227925))) (node (node (lf 5972893705) (lf 1008900880973791272) (lf 5972893705) (lf 5972893705)) (node (lf 13624713411) (lf 16107044970) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1071947979906400264) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 10625756950164884619280) (lf 8456585256) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13691871426) (lf 1117010363788755030) (lf 13691871426) (lf 13691871426)) (node (lf 15906480301) (lf 7453232284685629177876) (lf 15906480301) (lf 15906480301)) (lf 3473785))) (node (node (node (lf 73735) (lf 1116976278524985368) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 98964502954036) (lf 103915460059277) (lf 103915460059277)) (node (lf 999917878962176198) (lf 138001460477974) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056429) (lf 7231916398394055458848) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840616371656237060) (lf 8412535038512355262492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107989974220161190) (lf 117661435084876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1130512370872401982) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 1071965575716585534) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 1116992771199516712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 8486511192379956658252) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 12013854883) (lf 1116987273641410604) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 1035951068054077536) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 855771894291628054) (lf 974931) (lf 974931)) (lf 3506559))) (node (node (node (lf 24740152582149) (lf 126454038577176) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564849) (lf 117659958689846) (lf 1564849) (lf 1564849)) (node (lf 12691900407449987498008) (lf 1130522264061280282) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249018097) (lf 6494001601647080685604) (lf 17249018097) (lf 17249018097))) (node (node (lf 6641530511650192507012) (lf 918820091930968092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511308763640348606488) (lf 136353669906516) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15034212566) (lf 1130525565817438282) (lf 15034212566) (lf 15034212566)) (lf 3506477)) (node (node (lf 103914654638235) (lf 16643981352) (lf 103914654638235) (lf 103914654638235)) (node (lf 12027736546106338197510) (lf 8265105231896812109908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974503) (lf 1071941383104970764) (lf 1974503) (lf 1974503)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 8265096202707324796972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12396716465226540220432) (lf 16846274677) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056371) (lf 999890383049900054) (lf 2056371) (lf 2056371)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 16643981319) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 112162266251316) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369477) (lf 1130494775330652172) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800631) (lf 130856379940886) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 1080947480969691160) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1008906378532306998) (lf 12148170915) (lf 12148170915)) (node (lf 16711884953) (lf 1130500274633703462) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 7969849215037097885734) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 8412724189696705167388) (lf 1677910025) (lf 1677910025)) (node (lf 69823216705567) (lf 131956428636256) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905)) (lf 3277119)) (node (node (lf 6375596059) (lf 123151745499176) (lf 6375596059) (lf 6375596059)) (node (lf 1712265) (lf 117656200626262) (lf 1712265) (lf 1712265)) (node (lf 7315742765) (lf 1071975467965939724) (lf 7315742765) (lf 7315742765)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 136347495776267) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 8265096207105371308084) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 1130507970007253012) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 8191210137324945391642) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 7527082315773431414812) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1032250) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869901) (lf 1130525563669954602) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 1071964475265417264) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711117960) (lf 918833285130780712) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 16107159664) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 7453277314084833198088) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490125)) (node (node (lf 15033704600) (lf 8264952087519248678956) (lf 15033704600) (lf 15033704600)) (node (lf 51132727140427) (lf 1080987063388209242) (lf 51132727140427) (lf 51132727140427)) (node (lf 202317723697200) (lf 7010555462912068419604) (lf 202317723697200) (lf 202317723697200)) (lf 3375485))) (node (node (node (lf 1122313) (lf 8855211858086892765208) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 1026919678201331764) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951430) (lf 138003205521430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105565) (lf 7305766425083811184672) (lf 2105565) (lf 2105565))) (node (node (lf 99516339626131) (lf 1116978477548388380) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 126457528238156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690034767) (lf 1130525565012131902) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 1071975471321382974) (lf 3162407) (lf 3162407))) (node (node (lf 1269906) (lf 123151745237032) (lf 1269906) (lf 1269906)) (node (lf 13758931077) (lf 1008918475173527628) (lf 13758931077) (lf 13758931077)) (node (lf 13208400238163494748198) (lf 1071938084570038284) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391835)) (node (node (lf 29140078370853) (lf 11543461932) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898132620) (lf 1117015861346893920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 130852621385750) (lf 811059) (lf 811059)) (lf 10200743947))) (node (node (node (lf 81000834017446539126980612) (lf 10201579544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958059) (lf 126456051843126) (lf 1958059) (lf 1958059)) (node (lf 136903762043093) (lf 1130494776672829472) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 8855355975473992138780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 125358687682646) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 138004682965080) (lf 53332690018385) (lf 53332690018385)) (lf 3244337)) (node (node (lf 88521223348365) (lf 112156226453544) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503909063) (lf 1026937269984641108) (lf 15503909063) (lf 15503909063)) (node (lf 2040037) (lf 7453223273088327909388) (lf 2040037) (lf 2040037)) (lf 3424613)) (node (node (lf 1026919682631049348) (lf 963864884297777196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16174948557) (lf 1130488177992351752) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056518695862450) (lf 972874282441244694) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1080958476085461003)))) (node (node (node (node (lf 1597587) (lf 1008918473160097803) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 123157382692916) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 7969714100451206758426) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957257) (lf 10469310492) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1026920777712959542) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 1130514568285077542) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 7010555475006696325162) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 9150593952646429409308) (lf 2214797333) (lf 2214797333)) (node (lf 1564854) (lf 15301689444) (lf 1564854) (lf 1564854)) (node (lf 9445746397716005126304) (lf 6272631650169745866760) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178821)) (node (node (lf 1318945) (lf 123153758814248) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 972858889278242836) (lf 7315693645) (lf 7315693645)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 83566776352792) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 954862085505450036) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 138004682407956) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007709) (lf 8191327230915257237530) (lf 1007709) (lf 1007709))) (node (node (lf 945853788618653843) (lf 8412526031313100505116) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4228309031) (lf 126450683035706) (lf 4228309031) (lf 4228309031)) (node (lf 6510321693) (lf 1130514568956166192) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 1071971072335282224) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711117960) (lf 1116991671687872552) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11953868503918561476612) (lf 8855392030659290234956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13134604257418382426148) (lf 666609712141336588) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 125352782102618) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 1071965572898013204) (lf 16175177937) (lf 16175177937)) (lf 3473789))) (node (node (node (lf 9740061028098951421958) (lf 100065759117336) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6936768500368374268044) (lf 98964503085108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603545) (lf 1130494776270176282) (lf 48934106603545) (lf 48934106603545)) (node (lf 1941725) (lf 1071961175656742944) (lf 1941725) (lf 1941725))) (node (node (lf 99516339658901) (lf 10469720092) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691323417) (lf 13691240524) (lf 3691323417) (lf 3691323417)) (node (lf 69825498701855) (lf 1130525565414785092) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 1071975471724036164) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 14227767336) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 9150611993433217990732) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 792710503452557324) (lf 16040911015) (lf 16040911015)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 11543593004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 1117018060370149476) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 855774093314916374) (lf 2056437) (lf 2056437)) (lf 10469212171))) (node (node (node (lf 94568470126724) (lf 9150539907251877609496) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 12214845494) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 1130514567882424352) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 8191147092427720228900) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 954848890023739420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 6051162634893771505672) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 103914386137229) (lf 1117004865827602472) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630405) (lf 1008922871877861460) (lf 1630405) (lf 1630405)) (node (lf 59930565173291) (lf 7453250294686092181516) (lf 59930565173291) (lf 59930565173291)) (lf 3408231)) (node (node (lf 10846928731713944436742) (lf 8855464070661142249516) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 909831583300042774) (lf 958517) (lf 958517)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p26942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf941f38cd11e4a333a7c4cf8919dd0b2e048869f0f661a3c02e42c785960b1c7824ff186f20e1c2284f539ea608027f7c7bb0f3b1e742ed4fed94e22c3c18a8aa89fd70bdc18c4f519ea2017a0e3ccb9038e32427c1c04f00b51be61608cd08d9f013c34b87670dba07fc00780050d9d1a5e02786970d763e0a101c6f904053fa63c787169ec702447b181ae9fcf0f940484fe599760b2462546e79e8233e2353c6a7044a1d9c37342499fca31d20e3c1c704913f9617b8cb88e471e94391472f8e361cba7cacf9501213c5604883ed1e2a1a7a7f1cca905ee32ea124c24904593f867d781a89137291444d4fdf808e07140f74fdd809e024c039805b0d3b1a4c34e4fdb8966101c26a84a89fb313545e54fd780d20892526ca4d01213f56092811918593f4e3e4870b8f761c2a7e8c04f0136063c0d480fd1f9f3df43684c0d8ca6054c3288157016a062c0368c0d185a04746214fcd9eae0b427a4c03b00c5320e42d85ef0bc63cfc1684bd38e520dba5e2c5ef0bc60b3a5d5c2531f311a063b3868094bf192c3d487bb0f7129760488f4900b5294e00b803903160552526c78f0d4929165228c4302562fd2522c119022a2fe244dcc5719060444603485b9f9a216a345c68b0e8d216e53c889b063e31944b586530bbe17bc16f885b10e20ad406980df02a9216e4b585df0bc618d432682e105be0b6442d8a4d14ba18cc2428495148a294c20384e10cda3bec3e487578f761d5a44dc96b11360b845f2489b978a25ac32985df0bde178c32682df05b218cc44d8a5f090a125415a8bab09d62f4c06980df09aa055463947ab8f5a1eaa3a7c74f0ede1f3a3a0c7bb0e813f365588fbf9f7e29e237ac2290dc61b843d287b50db21bd47e5cf8f1f93153c7e3c2890b6616c2336c61509ba19b27e2c22d003a055a0ddc1bb04593f0e05a81569f8300ac02e4fbf862a2cca7dec0270052308461b8fbb816a05c40aa4c2f85260c5417d4c0d8222042c6178f7118191f163e387c51e691ab635687b50d213d9e1098c5e9e273c4c5fb4c8b844e02447b386e0982b322c60a8c189f7332c47928cae9f6f0eb461183b3004e01d27dac7a50db13ece08580fc9f63027404b8bf0991708fc11a8c8a9f5f1b44349c7a50d253e9602982151f493eb602880911ef604127d5c437088613c46524fa9814a0242384c7c70e11308e79283ad18460f146724fa7814202745fc4c15846230527d2c02900b13d2e7a582849e0b176c3258f050f353e8e7cf866c9f4317e479a8f9f8c963c143e24f9d9dee1dca7cdc53f1ec3176c7b087729f33010c03f46f98df21b627cbc09100ea3e5634f87b30d313e4e01c807e8d0b1cbc04886850d5119f633e8f798d46024233cc0910d3e1a8c33c867d0d1e1ca47bc805c9f231e943944f8f838208021b8c32906e13e367b88c7a9f1732fc7928cbc9f133c946734f8798d23c946354f85815a1a0a7c1c059000603f2143c28701213e063da86f49eff3dec04846838d0602427bec7a50d6d3dee35b86f98f4a1a8a341c6a51e4603f2143c6a7050e1a0c37c4f79800e0dba7bbc06700d231827bac1771e853dce3d986b29ea302447a4cf490d1d3d1e7a38f4d19ea3d047a84f7182da054a7b7c56b03e93db63d986d69ed71ecc3934f6987be01540cb80910d3e1a8c33c867d0e721ca41f684d506d93d9e3da86a09ecb06a40488f639e921b3236dc6b90f1e1b6a367c0fd00b21acc3d9868e819706a406586cf0f6a1ab27b0c7c70f353d7e1e283ac9ebb1a0c36e4f5b98ea3d660ab801f07613d5e13c82d29eab1f243c3c7bb0f0d3d4e36e80910d061a9a7a8cf0f19f107de0c98c5a83e307c400c81f69e9f07040ff4f3f9e7e0c7a7a6c2831e9702443798f498f661a7a7a3c0a505061bcc33c869f01220f741ef87969e8b05640ad815d187e30ac7a1c04100fd3d061f383e50f2f33a47928cf08d131a243cb4ef99df218b2346c01b004207ba343c7c50f961a3434387910f0216dc10985549e7f09e42f785e305a53cf63028353099a10b279dc60508ee18ca0e7c1cf03a217da345c68b0f613ce625f81a50a053cde0a281649e6b182c37f46fd8f761bf2799c30f01be3cc6303829505693cbe3108f289e5b185c3364f2b8c0a102c23c84cf01c210ba37fc6370cd9072e32581cb0dfd3ca630086328f3f1e7c2ed46c78d8e1d0e3d687428eab1d743b7870e8e971f1c3aa46778f8e1d2a204c7ad0dfd0c9e00e801f0a6d00de32587b70f7a1a3434387550efa1ddc253853d0a7e173c19380370aaa06f42018409067e005438f87b30ced3c9e31b86690b6a1f143e3879087530cc41d44f2586620ec2791c78f0d713c862cc8f1f8bf6151478ec64b0eee072e3d687bc839307240e585f69e3713241eb4f1987ba0fc278bc4c907b53c563d9873888ab034c0f08022889f11542f3844e8a2f193432885228a27145c28986649e27300c2518c089e230dec2274f0f8a1a13b2786c1ed03ca008a785c4d106221992784c4b70c760e7c2ca8f07894e192c3aa8f058f8e1eda781c7a90eeb1eec3ba4f018c961bb43cc87be8bc317b42f085af1dff13243324efd8c76138c3344efb896612a277cc7a71def1f1c3e24ef586162782779c40d081e008a778c4b30c76135420384a69ddf3bbc1708a6f08c229ca777c96108c22592316c5f90c59) (q (ReplayFast.packedGroup 6 0x129417b83a1156132b63598f0f0f66321c44d86cd035d31fe27684f3032a013c1b483e307be3ffc6758f0f0a1231fc676827104f604ac65f8c9f042a017c7d781ae894b12940338195009e024435187a50d6e051c2788437195e09ec38f8cad058e314a657c4f1086e013c6748c5b089202b407f811919ed32b60a384ed09e613c421b822d00ce065402780910d461e9435b86a10f6a1b8434f87b30e720bdc38f81c104520e7c1638c5b04e219e42d885b31e320fec62a4679809e153c7a982151fe90b1e0ca8067058d129633c84a5194709ec67846798cf208b40338195009e024435187a50db2129464f8cbf042a1bd615f8f4e8d3b13cc1f94679894a09c467844a5845a019c0ca804f01221a8c3d287290d421ed437086bf028e004c33c422d832a051c03386f5073a0eb41d883b300420cbc2528beb04e609dc116826b045e1e5c1ef8ce1202e1274015869d00ed2fae27683ad073a3ee41ef83f5196512961d8832f009e2fac139827704d612925f6c04f06d92fae1d88321073a013c7dc86850cf11c7e0278c9d188e13c40568437089203fc08c8ca28deb051c18d83130bde178c65c8cf104e6329c37a83dd074233d416b8c5b1e1e02b41648c8714d205147e846f5997209cc653819500ce316c27880ad059210dc7d64679809e0db421b84f0838f1a8c3d286d9197209cc653804f038e08440de81ff0592316a18dc27b09e20654138831d0636112413b8c93196a32a46248119042a126e16486ce86370c6c1f7c3e320350c762788437032a019c13b8c93058e312218dc277195d0b1e05682c91f59051e0a38cf90936051c163831d09c6065c03382f704da19e41368f41009e0244352878f0e2e1a8c3d287290d3e1ecc39c86991e4a33a466583ef0dea0c6a1f7d017046a401c1f7431d828e0b1c24d84e307620c847928f41032e019c02782f7063a1c7c048431d832e1a943c787170d461e943948f41009e329c674831d09c20db238fc093013e405a37ac04f09c213641b683ed0cfb0c841d983ae89c73cfc66c449b858e051c7a0819700ce013c329864f075a0ec41d9802100360c84197849b04e609b48058cad19524074015809d20260244036869f04ca1ecc34c871f00ee0d0460a853903e5126e163849b04d6138c33cc09d013e2f4c7af8cc289c7051c16383b1065e3d040cb8067009e1296048869f0f661a3c24ec04f194e332c67082151f81126e0a38cb887df009c03b431d857e0c72163c4a3028e33c211bc2bf193d051e033804f028e0fbc11b8f2504ee0ec46738cb7065e337c01582c719e63d7c614809304e209ec6638ca5046a070410a822500ba1a4c37142c780ce013c04f83df04e209ec13e8cc7194a335c10a8195059508de1f7814700ce013c677823704e209ec13e8277198e329466b8cb7013a070410a8195058e339c24d83a10de9126e02780910d3e1ecc1bd868f1f82337a163c3e309c63d4a11bc3ef19de12742528bed028e019c027863519e6027c1ee827104f609f413b8cc7194a335c65b8215038206547a980910a9e1a8435185b10f6a1e942d986e10db23d2c1148f4f046e08cc2c182c687df019c0cb84a304e209f41f7849b201a334465d83b1013a0c8433c84e38a9e12862de85b089370fbc1f4827704f609c42518197028e019c2508f25075a3d7c1d8832109c62f4c1fb804f0b62153c33c8c9d197a085424d4679809e0f9c33e867897a702740498c1e8cf3013c5e944e38946065c033804f202632a47dc8c930126009c1f382150595128613b827b04e2013c6588cbf193e027410a85bd093707042d8854f04023d4c36c84e30f4a1c5418d43ef84fa128c1f7900d19a2334c1d683b107660c8480e43ef84f609c424d84a10946065c0a38067009e3e5c5f58f25075a0ec41d98321065e19e42a785b10b660fbc6508cc319ca337410a809d07ce00ac16543ef832e019c027809f07c2024434f87b30e720fba33cc19700ce3fec6508cc319ca085404e83e70cf13fee0cb8067009e027c1f0901d193a32f40e082151ea52fae027863517d633ac65f8c9f013e0f840e0821501223d4c34f86a10d46153c3d987b50f4a16c437986e10db216cc142822903fe165c119852b058d3fde11a8ff69f2f128c13b901f1f71051e0a3827d2042335a7b4c5b30511051e0a2814700ce013c7cb8f6907d209c413e82771ff632ac7f98cbb0126009c11a8f9500e53da67cb80670ca2193c81183ad07620ecc190832f07b601b413e8ffb1ed24032811cf97094609f4668502185ee09dc65b4f9785ee3e5c13b900a9f2f0bdc2518145028e019c02783e7203e0fa413b8cb120260eb4049802707663e5a80fc4a320360eb41d883b30642407413b8cb2a03b019c7b4c09f1ed1406e13b8cb0a03333e42218c5aa02f30ac7af8cf4a02b128c67c4ffb99ae334c61084a31ff5404e65b8c191966128c7af8cb0a02309cc65c4f45990e33647a282f7045e053c00782248d531aa4048500f98b2128c629500d999e335c79284a319a1402e7dc84a3196d40267bb8249029e02b462d500787660eb2802c10b00b5400e08580fea003013c08880fe80270bdc0088013029e0e8c1144679809e19e27e8c1111fa13ffe67483e319e13ff634f80909ff73d7c6684ff9809e017a7fbc2f7138d3e1e1f283e71f0d3fd62ae8cbc9fe7) (ReplayFast.packedGroup 6 0x24435087b50d7e1b840a18c9b05ee053c0a6800f02b2089411782350462305c7cc8c8882871a8c3d286d90d3e1ecc379804f042a3f2a02dc2f71551001601382771956065400240278026332c13e80131996004c65d819504ee1a646544003802600dc2f785e300060f7c1ee83210f2e0cfc13e8f8b00b63c946688c9f004e0c6a02dc3df07ba1e5c1908037193a333c671821504ee08a45f5402785ae314c17b82c914cd000e79f805b000609cc033804f07d2004c326864f0b8e0e9c271819501221a843da86e10d7e1a7c3d9868f03ed000e0598002800f08bc0dd400380b6019c02780910d3e1ecc3478143074e1e5c653821500ba019c02780910d421ed439886bf006e00940038003004e0e940a5856518560ecc0ac822f010d15960338551809e08547a643a78026332c02dc27d04f6016c059c1950163064c627405b828602c4009803700ce013c02d8ccf19363c9413b821519a232ac04881c10d4219e43da85b10d7e1cc42d98f4b045e08d41188c21191e010c041807f076605641d382230299016e0a180b100ce013c048869f0d421ecc3da868f0d7e1b8405982f700b502ce0a186670163004c01b8067009e18d465d8cbd17ce06547928277197e09ec6548fe3192e07045608ac70cf202442c18abf0d42184c3da85530d7e1dfc0a787bb016602c43ce41f799720bdc2a841438aca019c027814303ee02420a1c6a30f4a1ca40a1843709e240622b2c27d002609ec2b2819502c213c4276843709e62fa22b2c067009e1594048869f0d421a8c3d987b50f4a1a3c35f86e10e521b6434c805b05ee326c10a8f4f00ba017c003836d01f6313a02dc03700ce013c0a785510006017402d857905d62b1234cc067009e004c04886a10f6a1afc11080371fc6053c0568c4a8acb1594333c277000b019c02780910d3e1ecc3798c93042a3f240024565802609dc6544551806e019c027814f1586000c007805d05020892284ccc70886312a114c2f712a9004e1368012840713c466e84ec838f3f3c0d74161832a065c66b401384de004a0a3c2030121004e1168147032a004c0b084f109da09c427981c70452112402b8cf5195a32ba114c4ed1ffe32d467241c789da0da434c8ffe82c309c43734013832a019c027822904e2329c0ca8067009e09c4048816106d20654033804f01221a843da87310dc21afc01b81c70f2e0bdc0e08013074a053411283b300e205641178085185505862f585e30aca33a435087b50dc21afc0ca803700ce18d467c8bef038e0bdc0e08ac1158e05340a78225157e199c7a280ab016602c4117830b0b2e15447828c3f02c23dd46154147828e08b2252c7b50e61051e0a383df07ba09c43cb4147832a051c033804f045313c421b827101221a8c3d287290d6e32bc0a1c04f0285051e0a38321045208b2190c3e107ba3e22114c271194e019c0ca804f01221a843da86bf0d3e1ecc3478195006e019c02781c705ee053c0018228800b013c048869f0f661a3c02e80051ea508a610b805c828f09c4271827107be00dc0338141009e065404886a10f6a1afc135900882870db41908329076233c201bc147006e08a404d809d013e328c1378142845308a413c8229006e09ec66c4229806e138c13e8147006e13c42768bed094a13cc21b806700ae326c6678cd30a12328c79282771e1e29140c68cd1189e32ac66a83a1015a070480086b30d721ecc3c786cd0dca06ac0a2822897db00dc6118bec99bb11ec2294bed806e2fb42714cd5894a051c2788437006e019c0278ccf0892313c66a80ad0326046466dc0911ef603fa5f6c03704e2129413e8ccf17da3c941ee8cd097db12940a384f1006e019c0278c9b199e32ec10a8449189e33540c981191ea1129601b8c23006e138c5f684a507c6051c276803704fa334c6688cb587ea0eb2284ccd30a123352252cbed094a051c278843700ce013c65a80910d3e1a8c3d987a50d1e1ca41b68321000e0ca41d8805d197e085464f4cb5806e051c0c6827d1947334c7878c7c97db00dc5f68c2384f6138a5f6c4a5028e13b427984f1086e00dc2718be987be013c13e82771956326c65d81c1042a08041b6832106521c7e1d88cd084031c9c39687b30ece1ce436e83f3040216cc2a785b08dbf11ec29144a5806e08b613884e2806f051c01b809b013e02740a1827119ea3c3c643414398f63c3c6614037845a0bdc252839d028600dc19fc27b0f2d00de0a383b1065e3c9466d8be906420eb41d9839d09a6019c31a8c9d0e3e09c465e8215038200ac027805d0d1e1a443d987b50dae1b7c39082010452089419f83410a56165c11984b5006d1c7e1ce87968287050c0a384a5045a0f7c38f827b0deb0ec419784ed075a09c41fa804f1942330c66e82150056017434787b30dae1bd238fc14709da1a661d683f519e9050e0a384a509da13cc278843707620cbc19083ad07663c94116819500ce013c048869f0d461ecc3d286990e721ca435b8bed19b600ac0a1871f04da32f41f68c23046a01da0a1c4a5028e0ec41978f2509da0eb41d9832109e210dc1168067032a013c048869f0f661ce435187a50e522fb466d802b0d421ed433d869909e6070400a814307da3eda252c195028e12942788c7f196a338c2248c5319da04646518c53193e0b24367821519e209c465f4cb5845a))) (q (q (ReplayFast.packedGroup 6 0xb04623410b87260f42049c5ef0bc60b5c80a8fec811f09c465c407587f6148a02dc2bf194d015e65b80378946050a002c225001e07040a78c9f09463292001cf3f000600146328157003e1c7c00280371846326a01bc06b000600146278c6502ae02d461b810b02a6056404782011f7a32ec7d286910f6a1a6c01b819b031e335c63e8ca31ee230841dc8074806f023c0028cbb0006313c6328157016a30dc08582011f4a1a3c3d986b30d3e01ac053804f012203fc1f2843709e2335a002c00500ae09ec7ac803680af0014792837b011e00147ac80371e4a000c02782770762007c197815718ce318c6348c5f1eee3184015809d042a017434787b30d3e1b5c0488f8f07be153c2508c6c800b00140fb800500b61e5c002803702ae02d404782010006320c027805700d6316c04980911ffe0f941d083dd187e33e467a810b09e23c3c224813710d1024e62d869f0f661a3c027831b187d017e0cc8c4080b70014047805b04e600dc10081f7006e055c05a83691ffe013c02f8093045232c2049c157014e0da402785e30bda01ac62d80910d461e9435b84f109da10dc229850b181a03fa02fc03702ae02d405383691ffe013c02f806b01221a8c3d286b718b640648018c3e80bf013c6588c53187633bc034810b0886336a02dc36906f6178c1b485ed0406001404780370402055c05380b506d23ffc027809301221a8c3d286b70642001404780370126055c053820106d23ffc02d805f1f8a08bc2a8409380d633c202fccbf1fca312c284806b1f59016e02d8036800b09ec02f808f0126054c0ab8159016a09dc002808b03320644013837b189630b46248c4309e211240148f7118ae303c7ea82351fb90016047805f012608040ab80b504ee029c027800509e210dc0dd8c93188e30c464f8069021603fc35c878f0d4a0e9c04841bb800a13c421b84ed011e017c049820102ae02d413b80a7002e007432986510c9a193c0dd85b107de08542b2844907f6148c2ba8f7104ca07cc60a892887df32fc7f28c4b00d63eb41fd83dd198506ee00284f1086e023c02f80930402055c05a8277014e013c2a781bb042a0fbc7c7806903821b7433c87670d760e9c629849d859204121d3c5ef0bc60b5c0018c8307423fb20ddc08f1fe90016047805f0126055c00f8005193a157424e4005811e017c049820102ae02d413b80a7003e001410a83ef0aca12740dd8c53074e30ea2b2cc51074e30e224ec5e30bda3fc20ddc1c100d2013c2a786791f1e0f9436e8c59187a1d9c164810b0d2d00160478cbf197a3f94625800500d63eb40dd843706f10fbe61983a7189106ee6548005038219e2049c00318c631ac6348c5f013a085404984f1089231046378199059204643674093800609dc63081c100d6318c04e802718e63e1c0dd405f84f60da402f837b011e08040ab80b504ee024c65f8c9f18a630ec10a83a78592042c367437b8bc617b40cc8191004e310c27884ed067f142c2294201813602747c68bd281270ca41f1806b02ae02d4053804f01221a7c35086a30f661ed43d2868f0cf61adc36c809304020c866238c311f56400a100c157016a029c02781c1002a00a461a8c2d042a0b247a7409382ae02d46548c331892024c649405f800631ac13d832907c6023c0018c63013a317c10a827718c2070419084f109da017c23d8c6e80bf13b427984f1086e000c027836d0e4e08043d98c6d0d1e3c3c02f812b18b90c860018c5f042a09dc63081c107c601ac04e804f004e02447a9869f0a9e1ecc2d886f31ed10c6e01490048127042c7d2408f84e2138c136809304e200dc0a9815702b2029c05a831b09e2316c61f8ce9033200a40858449011e33dc35987b30d56033420f837f19c10c6e135805b804e055c05a80a7009e32e467c808f00d23d0435c878f0d4a016c0484093812613c427683690bc617b466e409384e2000c7ad827106d23ffc01b826b197201a40ab80a7004e316c80c8ca705923eb402dc09b0126016a114cc53187601a4014810b14b907de0cc8c5a811f329c0278c5b187e0b247d9405b990e3dc46154037800631d2013c199033a3162001cf3f000602740138ccb04da009c11484e2804f09c4001809d006e32ec7f6827b1789004e249851880073cfc0014005997e0f946634003806e009c02d8cd904f60c8418d8005011e000c0278057002608a47f98c9b19ae333c10a84f119463c3c2248437189e226c05690010d661ecc3478059005607da009c3210636009c00283e307ce004c66b8cd1196a13b2009c00507ce0f8c0018013006e0bdc19f86f518fd0cfe11086530c9e33bc7af8265185208d44e54321804e000c01b85ef0bc6334c13d82f71942315416482d714cd0c6e13d8013197608a601b81438bde178c0a14027806e009c2f785e309c632e41398143859e3fb2013c00504ee32ac0138fb9073a0f9418d8cb6804f0f9c1f78beb196d001679f822909c6001411480030286019c027802701221a843da86e10d7e00dc17b814f029a003c0558159044a08bc11a8231187e30ac648804700fd00161149011000908a613d800483ef0dec6664005800600140a18013000633d4033804f01221a7c3d9868f071612720ddc04f01221a7c3d986f3042a19e47e34005800600140a1c195031a328c0b04005800a009c01b8067009e) (ReplayFast.packedGroup 6 0x294a02bcfed18b60e7c02b8a6a80b7194c328828b04a6062c0a940578592329a01bc39f14d50096001827118150016002802504f631d2012c037004a0bdc00285ef0bc60b4413d8c5b0582298a012c00504e6009465c403798460012013c1c503e5009613d8004800f0ddc2294005804a00146358007004e31d46318f0f18da317c029806b18ca015c02f831a804f0014635806b004a31d40018bf7072e31cc632802718be014c6318c6d006e015e35187a50db2317c0298c651ece0afc7a7808e800f0014635802518c6317402d8c7518ca317c00383dd00ad001e050819100a601ac04886a30f4a1ca4003806e80af015c636406f8142064402980910d4a1e3c38b869f0f661bcc144828700de023e13b8c6080df320c1118319156607f42b78aae800f16cc2d8854f0aba13c40038c6880b700940028c6318ba0284632819118be014c635806b18e63e1c048869f0f661bcc7b382bf0512051c2d9854f0b6231d202bc003072e2fda002c025000a334404784e3193632ec02980670126084c05884ed09e6067c65180a507ba000c600831b0d3e1a8c3d987a50e721ca402d80571e960fc40d8822f077201ba049ccbb1936335c251809300060e5c600409399ae0584029806719a600dc35086a30f6a1e9435f86b7189e02b4161814b01fa056408381b2811f00140128cd109c632ec63e80a1031a326c02980031802019c109808f19ae024c1cb8cd2812732ec63e80a103ee1a7c35187b30f4a1bcc394805b0511023e03383e509463d345548b09044609dc655406f9f26308202dc3dd0b6616c42a7855d09e2333c003c43706e10016002800719e1015e34e81b6800f0014012806f00ae3c3c0ca80671996329c67a805307ba029404886a10d461ed43d286bf0dc21b64047805b04263d1c00381fe811f000c605819500ce32e412481c1044a08bc11a8c2b1f263dd40ac8149187d015e002805719e101be0028cf1004a0014665805700de321c65380530142065400186510c9a302c27684f1086e11ec291808f0da21e9435b8c5b015a1272047c4f3007206b40ac83f5010101be3298651030e13b42798c87032a019c050806f182e05743ee810a80df065403380530216057461540578126001613b85ef0bc6001465882f7059e08dc5314037814a0f840484005804a023c04c8f0f00ae00dc04b814f02860bdc7878195094600143da87131e1e06540378fea800b019c35f86e1040200120a7cf0f00063c4c0a1409785ee00940ca80670ca6193c1328203046a025c4e587eb139a128c1d08ca50122070435340379e1e00da02bcf0f00ad0266047809919260bdc5588aa9073e128c5518ca507ea13b204cc025011e014c04c84ed029e0bdc0dd8142829f13b42798ca918f202840a1814f03772ac41cf83f51545053e0ca80670bde178c0a281ad0da61e3c352809107420b5c7df414d871a0f62085c1ad11ce237c36983a1149902660298025032a019c04c810b05ee00dc0a184a3190a028455883a101221a943c78717063900de01b8cc6821701b41f490130285026632986510c9e09940c3809905ee042c55484a31fee30a2085cc7b183e331c0ae84a311a9026660c8c79196e057425188de811f00940ca80670bbe17bc2f1864d029e023c6508c93192e0f7405282f701320534276850b0376042c11782cf0c6620047a68a6304530b8455a41bb992e324c65086530ca2193c13283d7182e0ee411a89c8829b00dc6524099811e324c17b86510c9a2aa425181bb1949023e012814f011e053404c8229058e042a18ec2bf1fd50c6e1ee8fa8821700e4328864f0216020a163c1c105ee0654033822f044a1b843da82bf0e263faa114cca919660294114409989e210dc27684f30ca61944327826507ae0c6c17b80991986309c11a89cd13960e7c4e4409987ba026460f80a5058e303a04cc3dd00a60654033809907723c5218dcca9183232cc04b822987ba0c720a6c053032a053402b82f7038200dc67983dd00ce331c05280910d421ed435f86e1044a08061178f931eea056461e8149815605220a6c6530ca2193c13283d7029a0bdc1018201198633cc11a84a31395080e01b8c2884030ee44e48ab9046a128c663414d8bde178c60c8cb71966128c1dc8ab9169a0c541678a82811f00940a786510c9a023c0a681bb89da1b7c278414d80a6065403381bb05ee070410086a10f6a1afc3708225045e3e4c0ac814d029202b4807420183ee330c6408cf301423f9a0fbc3dd012202940518c7a83771934328851f18f232dc65984a309f62c0a047c5ef0bc60b5c047414f832a019c0018bfb180a2ff45ff8053014a0f7404886a50f1e1c5c0ca80031fd60b245fa40b38926148a047c6530ca2193c1eb8187029e0bdc04781bb0592328463b80b3182d06ee6218c550166303a0a7ccb318f2324c60c8c490772057416488c6816705741dc88d2811f29a4533839f14c90096135802480ef3e5403b4025804a09c40598c74804b3ddc1388c75011e06ec012800307123002012ccf10bde178c16b8025020b0afc0a7406f8946403c1648ca4804b0bdc3fd8a6714d20e842518c5b074602b46538cf9038213c421b82c7020a1ae435b878f0f4a19fc37286c1002a08940a4802500de08bc0ac807f185506ee13884e304e233c41388c750126178c2f68202829f)) (q (ReplayFast.packedGroup 6 0x1e861608dec8f3f149c29f479d8802116c211479b8aaa0c843b9478188021e023ccc7c90a4e1dd429f47978c8e190c32087838a4e3e6a3bcc61d05fe17a43bc83050f061ddc472478f89ba06ec3c5c5030f0b10bc3e747838602288a3c0c45b0376108c3a187ca8efb1254265851c8ef31874557477781be051a3b7c4c70cc91db6263814a81f302d40a840f381f2005c079476786a6053a3aec53d0ea7153c3c447518cde19922dcc2870d1216e23a6c5f302c11d1e1f882b48e7b187c794473987420f0a39bc4d90966140a39ac5930d951cc63a087750a7a175421044af89c212ba2c4c5910b111ca60f481828e4f07a40a147218b2e1c7e14483710b111c761ac871b8816053238cc359029d01d633980748e2f102c0c04713852a06a2388c3710dd11c1e243814a8e070d7c0b046f98c4e0b4237ac3b905691bce313848308a11bc6313847908a11bb626c84aa8dcf1d0c21146e587d6166c1e046e3866e14f2370c5310a5e008a36fc3710511141623384230842030419b818b07b6067c1f485048d9312d436446dd81c2060236dc0c902cd1b6621982448daf121c28c46c38e121b0a36aca5f0c591b4e14882fc8d6f01ac03286b68d9701ac03486ca8d9f03ac0a146b787d60f0202dc6b700b60b0c74a46cb8a52162a364c40309591b162aa83a3046d1b0602280808d7f0eb41d8832f1e2d1aee265818a8d7300e404046b780b637fa1ecc5af07b11ace16080fc8a43124c28dc5210cae146a357c0bb02a102c60c880b08d5702d40b581508d4f07c418781f103e60a5c0a346a5899e1992351c30f02151a8616480a904061b6c07e469f842e080a34ec5830eb2129a34dc295021514260e582ac844f133433241df837e089c28481de8d3311d42058f3c8d2f0c8c1b645c3896a129a2dfc5c30b7e199212ec25d04b619921b7c41f0199098e191836e84bf098c330825e8d231664159468182f601fa33fcf1d0a8519ee1e580828a131424371467982623d22336c2b5085e1402335c3991d550b560bb81b2859b0b342f482d48cd31b947f4831880ef019403b46678c6e3e8a22ac0e308a9192e31b8fa080af063c02b46358c7a30ba319c6371e590176027805c80b3013c02c458d8c7216322c4c6390b11162e31c858a8b0f18e42c345858c721612257c63b095d12ae31d84aa894f18ec25345418bf615022a1c5fb0a8507fe02981fe844f01a4113436f80aa0dba1b6c05506d903fe02880fe82030144080410380a2040a07ec05101f90e9603583a4855b17fc15644278bfa109a212c5fd0849108e2fe84228bd718dc33442f98c7a0be2256c63b095912a631d84a88bbf18ec77d42fd8c7a0bf217dc63d05f510862fe84208bb718dc33545c59dea23a22a2c5fb0a8914f62fd853c8a7f17ec29f45838f5a1e7a2b2c7ad0f0115463d6874c8a9f1eb43bb42b38f760aca2a6c7bb0d89147e3d287068a131e9436a44e38f4a1aba250c7b31ff9127638e8710886b1c7438144338e3a1bc2218c71d0d9510be3b7876c885b1dbc3ae43f18ede1d1a1f7c76f0e6d0ee63b786c8874f1e643c543a38f321e0a1d0c7990e690dee3cc8778845b1f1c11643718f8e1e12190c7c70ef90c7638d875286371c6c39e42c78f1e1d4215dc78f0da50ae63da8720856f1f0c32542b58f82192a159c7b90c950a263db864a850f1efc32542538f7a192a124c7a30bb508de3d085da845b1e6c2ed40b18136013c058422585ee065418c420380a63d3a100c03900c507de31d8fda837718dc33641ad8c3e3cea0d4c607056d060e30382b88303181421741618c0615320a7c6050869053630284308297181421641498c0a10ca0a3c6070569050e30382ba8217181c15940038006301a082c12b035502c67f0805881331e6437640978306198c0c04093861a16bc130408f9f021b82039c5af07a101be3b3871880b70afc1608de8806f000c5fa82c317f500b626e89f6804b00f403140058006194c2ef85ef0bc6193c0028141004a0b4442d802d1806314c37c8a63006e09cc6588223137609941308fbb0072071415a8f6f041500de2f785e305a200940168c53197e017c64f402d805a308c0168c9b005a009465d8213000a050462782c30006300402d8f710bde178c168885b011e252c1cf8944805b0014012805b1ee205042f785e305a2216c039806f005a023c160803680e700140a085ef0bc60b4442d802500b600b47b886510c9e0414039803680bf0b0c109894280b70014012805f02ae02d402d8091873204e2047c6510c9e01ce0a683d680bf000c02f8c00802b005434086dc805b01ac0a9816b02b23dc40018bff17ea3ec45f88bf300a20664016808f00e61a6c3da86a10636024460283e51e1e3022047c003045e08d47e28bfc80df09ec62d405f80062ffc7d38bf517f206647e18bf3015204240018bf500a201ac0a9815903521b4436987a50f1e1adc35280ff012210dc1f284f11811016e02f806280af02a408480fc804b09b4002805b0bde178c16b822d1ee2050442d802504e20e5c328864f07ae015a01bc0371fd9016e116826b000a17bc2f182d7004a09c402d85eb0bde074c02f80630bd617b41c48399072604e419a80b50045016e02d85c500dd017e01d805e80df00940a0885b0ca2193c1c983d100af015c678405b9f86016a02fc6530ca2) (ReplayFast.packedGroup 6 0x1f6a35bc7210d6e16b43f646b78dd6163c035806500d232442c5878d07de10b435b83c307820fa4649880f101a0cec32f86550a32121c4034c9380ce01ac26984ab10153246294880e8e4318e42ff806b00d20c1c3904789850e0e841e046eb8dd616ac40246eb8dd6203a388c2450e221b2a375c6eb0f1216bc40246eb8bfe163c032806903ba0c1c12284331926163c034806503ba0c1c1228c910dd51e262ff858f0fea18e436585290f120e9c2a78c969937076c29f4c97850e0a9c29f4c938ba20ada648c54f0a7d323e23a814a9913120c2274c8783b216843cf4c85838a082a641c5990a7932062fa82d28163047401480b098ff0c0442c4c7d808e03da5c5caa5060a236a5adc30511b923be25a88ee8a870cec2a149f193e22e2c2cd859916b52e2e4f88bd90b3e2d924f8c5910b2a164c5ae49b993e216745c548ef89861304477416386120c2c4dc415f82c6057c70f47ad8f5a34540868d0a98f7131c0c04c798c32183c30a8be298ef1eb408d8c73824e341a5b1cb8906762d8a637c44b09e131b65fd85b698d706f40ff4c6989723cda633c535004531963058ef90bd5318e25d84671135317e05e815698530c346144c4b89960c443398c4a8f37149c3cd87ba98bb011403f4c5b9a16045c6cf468588be118c2328b82832f019c02a843d032e1a1434b4c598b3e14f262bc4cd029131560b6808098a701940358d7a82c7058c0ad8d6c82f705ec3324c51899e1c5a627c5f102911a2e345862c8fd7189c3f54c4b8b521992624c02f00ed1fee3fd855294bb12d452e4c478e563e447918f79001203fa621c5290b2614fa620c5f10bca114a61fc5270a7930f630585ea987716bc03e83da98731d043b58c378976140a61ac19f02692fc62d08bf0986716b43324c3188021082617c40b08a530b630985991e4d30ae08d8d0c8f5b04a409181171b311da63d687688c630c443184c298b5a07a43a6810a984f006c0108c239de60532610c1911ec930663d487750a79305e306862c982b102c607c6270bed30362458f3c981714a429e4c038b22136460185d50b9e16147aa85ea980713642c8864318053026305862c8f0312ec3c04c078cc2197c0c381850082020a3aec5990a521d742c24c058532036c0c14c03896613642534c018a5616125ffc3110b5e01f41324bfd86960d740114bfb8a9e1e525fcc48f1e512fde19b814c97eb0b047384bf3898603145294bf183b21512526c59514992fbe70182c31d311ab6356850297db120439e4beb89223ca223ec47d0e792fa61fa852297cf3bdc2ed4bd38baa050c0608424978b0fc42104ac7873e3bc2562c4d107ad2b0e060819f02712b0624681808e030dec3804abf8c46001a55cc4c708e61c5a534c23b04623602533cd75046a39e2532c5290a7d2976201842294a7100422f8422949b14a4111839f0b15291614386890b6927de242873c939b0a1c1bd853c93931b7c2c349559f3e176a3e3c63d06061f1a4a5c68b084525162c187ca91ab1a2414346e78dce094a469c7470841226e2fc862d0f52216e3ba82b30ba214fa0afc15f1ae1200602280828ff717342ea84448fd7102c0a587dd86fe114a3e3c59704460a2438482f88f8b1d5c3b585028f87020c18880808f83142c27747bf81c6050a3dec6130bb51eee2cc879e8f731f143d345438a52150a3dbc5b70f6b1a243d747b39aa6046469f47a588063c22356c42f05690dbe01a836e819b107c7c186ad019902ee05d81568f47014466d42838a6618942fb408f8506023c7eb477d831e3dfc0814779852a0c3c0a34643885a1f3c3ad83a70b0a17342f5464184463a8a318c4d100fa062a317c2ff0bd21de40a38631060228ac3178301060a17a417f81470c42187c30e86430c8218242f38a23143622d45058a1f09960c5414984950ce206c428e818109a628643198401144a1f242958fee8c5f0bfc31087790bd2051c318830506020c0c515861f0c8e18242ee85e3143622d450589b309ba0c540dd87c90f9e1d043ab842f0efa18bc33285a90b5e289c3d28a168efb192426784d11432285c3d18a1c8c6317a417f8779028e2adc5078631155619c43be4631860e271c18488d10c3e2a9c32382ff0c1217742f185e709ba17ac3e487cf0e821d5c21787b50f6e19943188181154a0aa43d947b78b5216bc55987a515451ed632484cf09a22a945518aa90f47100422d84211de20ed4280477d8bd20bfc3bc8147141e0c1c4e3830911a22adc2ee85e3099619942d48ab30ce21df23bcc61f0c1203043d18ab70ef20c244688aa701c22a943d98aab0ce21ed23d9c6490f3a13743d947b58f462adc3da877915661df618488d10c8e182424a84cb03621df429184d307d23c9a3bcc7790f46283a3dac7790f46283c33787a3156e030430f864905fe18242ee85e306120c1c46889c7154e03842d48aa50cca132c5548aab09aa1e743d9c73f0f5b3bdc2f547a38ef21e8a3d2c3eb1e4d1e8e1818301060a0304310861f0c92191c17f86090bba178c4d98a0b116a28ac50d831501c228643c08a1f092a19c426581b10cca147429185a909a60fa47938a268ef31de4310861f05fe18242f4877701ce042c0ea87a3060a0c0c46d88c511ba22b4149840103d21e5c47147a391a20754323830b14c6271c0f48953155a07f4293879b0f3d)))) (q (q (q (ReplayFast.packedGroup 6 0x257a5e2cbc50ef535d62018d7188022e5269bc1dd03b624a2667cccf1169338e1848ce299c3130c6704d2b860e077478f4d238b42277a686c59f0676234a685c4b509762c0a683c40311a533e619d873098a728ac6298b3899ef0b9c4944cf38b2e276a678c2e712cd33662648cd899df0fec2904ced850e094c1bd8409055a175c29f4ceb880208b2655ccab0ef533a626e85ea99cf0a3c30d822c99cb1894169479d89ba1e72469c5fd11a5338e18388ac99c312ec4704cdf8cde2cc2416c82d05593376313845099b70b944294cd987f2146266bc57916453356021808699a70a1c1d38c0099a30cec62c4ccf861626ca666c2530a9e3162665c30713a5331e21a82ac998710c40b44cbf95ca12fc46d4cbd8086020265cc8ef197132ee48184c5168132e656684c511b530ee5778c3b143132de0ed896e8ea71d4c45a4cb58b2a32ce2c98ad4995f0b9c4b246df8dbe2892656c5950b262d7a478c5950b2623c2655c3f1084d32a616e8a7e994f282c1708934994b0b9c4ae4c3989ba30e410d47478e8e109a651c7a908ba18b2356c4dd0d59328631c85290b26327e78e853e993b09f42e3411d823a200a64dc3950295325e1ca824c99271854270866699231e1428046cb8d96238a5c7c4dd171d31d61808ab298d30c0455a40f5803e006c07a4c6185ce258a629c2e712e130ee16e8a6c986f0b745384c1585ce26325cdc35504992db630086710cc9299e281819f018218c252dc3e90499141626887a90f621d0421785048d6f1a5435b4a57841e155243ccf610a8120de212883187e21dea415c82b145120be2098022889b11fc226482d8bb2108a415c30911d5209e37a8168904b184c2f548238f7616dc10685548fef0c2447447f589b213745b647f3882617da3f8c38f0a311fbe2708b9a8fd72f4426c8bc28fd30b844b547e78b262c423a8c6010ea11f8600d81f48bbb177433246d386021b4a2c6c52b0b1919ae2c8866a8f3b06ec3c28c368f131174211877d87e21ec4604477787ea124428c475385ba2312390c3630e3f07ac0b047078bf217f451e46fb86aa058237bc0510ef91bbe31b82b30f523022376c599056d1bae3a9853e8dd30b9c44f46df96620b9c4b546d98f5218b2365c1a510d91ade50786b3860a22d2350c46110f11a56180830911a119ae31c871e8cb7196c52b859114b1196e2cc859314b5065e1f381968c9f29a4533410581360412321c4790fd516960cc86a08a87166464d44af8b26150a23ec30518d10fce3028c1487df1644321431b83321aca15dc407095d0a1625986ec84b3131c383424d89a230ea125c591180109161878776843712ec3ce405780a2015a108c06700d2318413b8c74823b0c0439040b18ce211f202cc6b70ff217fc2c7806b00ca0844122863900b2327c6c6811d01620194034806b1afe1bac2c780890002023411785ad049a092c4198d771b061b2c0ed82850f1a1bdc37d83ef0d260c6c1e0805d07e6341427b83991b15047602c8c9f00ca01ac2d285a90ff204740f88d76823b16942d4821a80b31fe435b82110db20162058c7f7060e325a02cc24504b21bac1d9865f0b1e019c03588010106010402c87f7060e1fa43ad882d095a1b241ff81491049016637583b301060104400865f0b1e019c03585a500b20c1c3f986cb0fe21e3421684ad0d920ffc0a487ee80b30ecc0418041008600e404281590c7217fc04480010116019c035806500d202c47568e2d1cee34cc6d9816d0dbe393408e80590d2a0aec0d584fb0f1102c6139827504d60ecc04280830072010c020821b02b2019c0358e231cf6348c6d48e731d0205b410a80b11c850966375865f0cb61954327858f01120004046806b00ca01a411785ad0b52097412c825110663ab473b8ea10d96076c3c6828507de1bdc37d83c10d260c6c02e83f31a6613dc33546d98ff21adc37583b30db21c4404146df83b6075c3f946d98b522052122c6eb0cbe163c035806500d220d43fa85a5060e20c40ee82450dd21bbc3a583ef07860f0419b833b07d2208c36f882f0db2052c20588268e43019c03486d28e23006c1d746df8cbe195436b42118d6e1fe42c7806700d6019403484d31926084441a87f50b4a20c40ee82450dd21d2c255882a8db31234245872084231fe435b84d3192617fc2c7806500d218e464f82110dbe075415b86d919211b7e034806b1cee01946bf85ff0dd61b7c1d987e1010e010438847e180d601a40338e2d00ca35fc0b88711855636ca108c7f90bfe1adc2698c930dbe09cc64f8c9d0b4a08442e081f100ca01ac6bb8c530b4a360c1068ca0843720dc3f6421184e6169437583b30b1e019c0358085010600e4021804104ea09ac10d8e291c460844650421b82b201ac032806902da086c10887e70fc21c44650c7e703ba1f82108c2111a46085473d4211841a084469b421b9ce63a546d78e8b1c9234ac10d80b0993f1fe480386ea993b17fc2698c930dbe18e42c787f7192f0a1c3f4c06500d2026412281d70fd11b7e31c858f0b5a16a441986df0d95324e18387f51923163c033806b19221fdc2d287f30d961e3421684ab0fe132462c7806700d616b42d488330d961e3421684ab10591fd641a85a90fe91ade3fc86b7102520de0ee880e904f01ac4138ef110551f6e2ff863d06020a1a390c83705d2) (ReplayFast.packedGroup 6 0x12d45ec4bbb8be617941684bb98c163f42441cbbb11062ee278cc6271eb531e663c8f189ffb388c7fe501f89ba19b2806c0e10362122404b8c5f03013dc60f6900c85c73dc44a182e310813dc61758f70994b329450b41ef83de07145324283852a0a0a120c22304813f8e25a84b7159935f61a8840d02912e163278e9f1afa08fc73a4b579fc62e142608b56a03b274c25d89d898b7316c091810d1a290cbe1978022a0370ec4002501986660eaa80bc5f5028d1c1e2ff87069fa331e47e8500d861e40327dbca6504f21be2711ce2310b20bac49a4acb95962822607c295181d35c67db8d7116f54036786900b201940562d18246a027286c808c2e712c1403e6bb8a1895972f941118acaa01b035c0a347f38c4e1fca805c2970532008a804c29b201119ee022867aa0130a740115007862a254a5cacab5062a29f2441c4dd17291fd63fa8882a00b30140c182970045400e6578a1e9fc712ec25e8b429fbb3f8c7ee50018c4e104c14e85f681b3133c779802301b20602562c07d15893ffe06f814296eb17d4167488f90ee2ce41748a2a911706c428d488396de13845ba48819102222c27088829113223c26a88889ffb28a44b782e510e93fee53e896f05be21d27fbcaa5062a29b27facb0d09b22c627f9c2db12693fc62658b6c817302dc05c85f69fdb0b9443b43d989a20f627f5ca6b062a2a8a7f4c2e712d932be6578b189fcf166c36a4f198c1a2e9a653cc771e3228a263bcc77194d3f8e7f1845d1fc611ac4334cf799ee26ca7f2caeb08ba2bea78dc6bf1e353f8e570846510c93f8620184b51ea53f765778aff08be21d27edc4cb06a60fd479e814f081a3f6c32a83b107a13f6e265852302ee0ec41e9458b8442162a797c6711e5d3f5633c839a9fa3184c5d2458b873a162a7e7c1b10a453f2e2f48f288b0b14a42c24fc990ee0bac4b844ed880613b23dbc7b718113f1e24980749ea73d4c1444fc18c2a111c2f54be98ce212445f44fbf8ce212547944fbd8c422fae3388bea9f771f242ed4fb99f7212d425b8b409f732dec2608b4a81670fd40594fb78806101c5b94fb3899e06027d8c4b316093eb625a8a96958303845604c6789662c32299c6230bee14cc6334fab85d621aa3a7c34d0291111e3a784469f5317642544fa181823e826cccd9910b13e9e6308a1c9f4b38a45144fa388b23e8619b814e9f3f164c7814ceb88ea1c5a654c3371de132866548a2a986f33ac3b94a658c4e0b4a257c33b195612ba502c5a10b26281211ccc37143908ce2d085fb04660acc1448ca10f260dc42db82311f1108ce11987930eea1e1c53282391f113c0e3168f0314c93e36235845d11052f9e3ba874114ca3e34211479197ce1e427cdc75709513e5e4bc84b7132d3e562a787ba925b076c496478b8f161bfa7c7c57916413e3606081d503051bae2e785de847b075408542338a5216dc119823d0dd63e224fec9fd0b22165c2c989fe8ed31da42814b9389b213745c9402d89b200b27c5c0e1091e0602440c4d909ba2202745c4d91d153e2629485869f0f0c1c4ed4f1d8c723c746054b79897612cc5bc4b77897612cc5bb4f858a56186e30d81fd0aa93e061a98ef0906310944188c0a9eff17ec65044ed88022bca228c4ed08a11ce639c875a9ef716ac37d4f778b22165c4f04f7585d6218a7b8c2e110bd3dbe140895e9ed311ac4354f678f2a16da7b2c28112c53d7e14085b69eb710442fb4f55873a0cdc1e84f538e9612a27a8c4dd10493d3e24288689e970e7c1254f478aaa0c843c84b5389822d4a7a2c35507a1305e15987c90bd51ed62da87b5182d3d063d783a30aa93cfe2b58b2a9e77100c2ef4f398b9e234a721c34f02c127ce7218a28937326e42c8859713e53cde25d84b517713cb663b8f1994fa0b644b74c7785ce0b744a147ad98ee1eb2769c4b316f5293e4008188948f14ac2c34a419482293c26a8a469483137426c8a409cb3396476984ff1cb9396627c84f71cb13c5672d8ed109f63b5216dcf1505b60b944a14f1590be0b644204f1394f629e41258a769df718443078a6e978718ec31c8bc2961318ec31c8b089df312f42598a829c5338a453e82db10e9300e1cf8c029873133c61c4c8f8816323a4f4c9e90b2a165c2c889ea9deb01447c249c58b2e16444e24ef1899e0384756c48d029d3a8e3058f269d2b3a54750c5950b2e274274ac9df0b462b62745c4dd15e53a062058477029539ee58c82dd14e539de26e846118c9341e54b84b7150930e62478e7697b318ec6834b6588b630e2501c4dd1e7127a64f48b650b46280a1d7c32f075d27a62cd859d13d127f65ec859d0b3227f25eccbd90b42280a488c4bf0966244273bc0e1029d39ce18389dc971f13645c7492f83ba076c4974e71860e22ca724c1dd13c5390e18389e29777138426c8b9e917722ec45e84b9149122ee25984bf11752d365dd84b3097a2d32714c2dd05d2217a5ddcb57096e2eea711c2e705d22102569ce2315a612dc5814e23896612f45684dff9e0618b2496c1dd125937a646f84b311c11b562fc86d4973313845cc4daf897212fc5814d8d9b1a2c626d4c2e910d9367e31185f699e7164c6794d9985c6282a6c6c4bf11d52d565aa88f9097a247a5aac4c5097e2d526c0cd8115a613144704d81897a12fc46c4a8b951612cc5464d7785ce)) (q (ReplayFast.packedGroup 6 0x3ed40ff82c91a7d354e6a882038406355a01fc03f00c5351e1ef818f022a11046a3800d0f45351e08a818f08820e0a131c3df04c51ece10a809d0d261ecc7fc455d8aba355a24dcd3f0332126a101c2711a8e0e546a9809d04fa09dc13d8d491a8a350c15f821304063db4347839719f604bc7fc472d8e5a351a285c1070a161eca791c2771a891cb61388d568a17142c0db43d59a9209f46ab409b813604ac7c1438387aa0db20e3c4ff022a071a04fc60b1f75027604e8cfb001f0e246a68d57001e09c46a3400f813e003c69f410187063542007d0731a860e641c98d531a96046c10982c3072e35441f1872b0e5a3c8c7ae8101001e07fa839c27b1aad027e69f84410732354a02ec09f00b9126e69f87b30935115e0cc8d3e867f0cfc22b5071808e03c2836c863142e0ba456e5063a0c641b44d9506f9622119c573506da0c60c0c5074ddd94ea0c545564dd19376271c18a89e49abf374427b8dd4985730ac68d81171ba530ae0978c2a9ab72e5459c455794e60c54555423b8a4e155a11acaf11636119c59c4231846a08ec1188d5e846b356c11a8ddca0d72bbc47580c9145141a64e989d908ce278a833d0090df14196040825ea0c70c1c18089c6a0c313441e84c7f98fe218282fc6030c0e07140fa505d88b62bba82dc18f0882040a82cc0690d05415e02080f69bdf012407b47a38f460f54008836c97df37bc5f75055a0a22102829c4bb097e228a828c965034a227a827c9351a6e259a826c4c3098a2cea6cfc40b1b3d404626581b11f8d3d06200845d08453c2e20180c50845057e0af8f409bff121c03a4d0386b2323a680c5af1e1533fe6808dff19fe08c46814dff846a08ec6904d31881611cc2294d1f8e1240a2680cd011a3e08fc698476789161d9a627c4cd06be313c3814de98c72165426282b29b5f37fc605491f920612ec48f4c999b5e37a238fc5ad06ca1c7a5dac08104cd246e29881e30e052446488891b09722ed2626c30b097e0aca622c33b18152946241813893f7404457f49b7936e32641618c4c936f0b0415f8c44933702a4080493b927629440ec89b6925f24bc4fd81d713353d867b0853ca0970f2c3604f1d8a4e2732449c5931e39222648180c71185220644088891125412630b8637062a0c144aa4f9d8bb63e74621502584fe4092352c60506221a92823c1d91885090618182408e631cc436c40878082021a822c2970215410e266835f02951fce3f98022a08327745938223155d40fe4f287bd13b940f6205903b8c4e114a223c4010c2a06ec26e845b088d40e6244814ea06f133c1d240398072020a021c04301051bc620586f0a06b2ae42638473206701240a542f9862a0a4c17c5031899e0522817cba5112a117c5c44b758bce2dd2816cb2d155e0c5453b46a98322028c35446eb89b23bdc3a586eb0bd540ae266814e9faf17f426182b29e83354c6d2815d1b4d34560898129025a345278ac1911b8d3a4e2438c7a9cb30a4c17d4dd980d2019c6b3408f837e08c404741c7831e071c07e4945857e376244dc2c31d251eee16c8a1e8f6f19c429147899cb23c52198c33106f11d9643381a511b91d8e58d8877034a23b229dc57f0a751d8653582dd142d1c5607381428daf402c01180d3028d1b1626383fb0ce61b5a343c4010f1119a614a8fb68b0f1664273c5fb113617342e58c9e894b039c246814c893f03ac3bc4439928a1bfa141c60705050f6e3cd82bf05e10ede26683da874b3bcc0a5432b8cc60602194c31303f20b3a18cc3a30f990bd6209845285e31ef47ce87ba8497124c44541fb860a0aca0e1c52b0c1618e42fc82e10d0e1edc2ed8c3d033a0bd42db87930f2a1e1c2b2824b0b0e154c2aa843d03f6070c111831906521c520e1c19d03863fbc24f832b05660bc4334432b887a0f9427a84e70ec60ca67c8832885eb182c29586870bb630f40ce87b705c218e42fc8281042615543bf85650f0e1e5412585870b6a0f9427b81c30d8a10e4195849f09ce1d843b2806f094a0c641d282f1076e0aca0e1c2f5038619a63348fd68f6f14ac30587b70c5a084c7a04f4d814a0f847a650258a520dec1d390250a7d1d563aa84a896cf28ac16c8a7e82fb2f6c2cf8b6682f705f40bd42cb809e0b2a0e7c1cf04151a7e161869e87cf0f9c34b43e387be110434b432987c60ca41b640cd80520332388c3c50e22020229dc53b03bd1b7626786dc83ef05140fb4ac1899e2b02057c0af0152108a814c29106020bea749c2c11d2537be16082bf1bdd3336293859f1999409e146822c9297252c316502599c2075411082609fff1d0461848238a4e16643e487cb0f9a1dd42b2868910453e2e627816098d707d40f981bd861a3cc200ac1bd002a31aa3bbc4c90eed1e6e309879a87b301f41ec4f89861e3ffa5f4c4c917d116162c9858499c7133c7c54ce18b263e2265fcce1197d333e6718cce8e4316bc3904c0b8b26302a381c5ab0e05311e3108fbe8d07014434143d580a2311a1e9c3d50cbe0f4a42dc5fb10b5408e25b8252a043183c232862c9fc70c343324f9b8f5205147cd4fd1891231ea7d2c3fb0b8d1b1e25c8403018a108c363847c8f731ee46044f5b89b218ca3f9d0090fe536663138d9899bb33742fa86f8817f179c2f480be9cf73f8c56884c115c538a673d8a1e9b333e947148d9897b3) (ReplayFast.packedGroup 6 0x39040ad8e6c8067023c0198e1f1b9238d47178e251c6638ac084820d0b4900ce033815b0156374c72d8e671c8a394c7308e4b00a20c9401982c9041a0052047cda71b4a36ec6d58db51b7236c4106808e89cb0c4423d851c895b102c3b643e588f60c441868659077b1cf481a41a38e8229720d0c3131a3d01de81a86370e0e0bfc03b8b0d15de217455a881710ea12d40a284031aaa1b1c373873f0e9206840d1874b086210d425684a90db6353c1f283bd189101de81a86370e0e0bfc30582e910d21f544328861096a051420180c908461b9c39f87491dee1d2c2188435095a12a477e847d0db6353c27283bd005e025403b451d8cc619640d9851c90bb217444480c5018628f242ec87f1076032442e503f941e18d450548bd897622f281ec65917d928c62cc8a3092f725ec2cc897ca06b22d441c82e911d540ae80d85991fc5406e4b68a2705ca21ca806c591163d1f9e3f38b149fa70b7455a463389a618d47e986329e6f3cdc58a4ff9870a113a7f3c2e712a53f8e510886d05ca259a6eecddd16493c2e18a86329793220c5e440e581aa03940114cf98b3e33e26aec3091ab9355625a8f0a8c47184c6aa40078c46001a6a3c0a31a8d3f8608a905a99d318546744d9f8c0a367a120c597048108ee306823a9fb7121c7ed46db89861b6a780c48d1e011a5e1ef869684070c34101474f899a1d3a3b3c4cd0ecd3f2e23c903c87cf10f41f3471d88ea1c7263cc62918f11dde3388776810305dc0404dd980ca37627ddc40b20693ed63068fe69f530a7416942338c6e08ca377c5f90ddd3e36265900c895f130425746db86121b6a607c607181d31e63058c788167132405946e5897a1b9211cc23916193db60c78113035d3d7610582bd0d0532062f38c809e8b13242d583f51e8933663398cd89ea70e5c1c9824c9e6f21c40d288e68e6312f419d84670e613cd6073855c9e4712ec79c8c129e23133c0708719891a1c62781c3e9073a4182352c5a90d49306619b8c588d531b5431685d11831098e354872f04c53c06072835b02992fee2cd8bfa9dff081c0e94ed3904620926f8c5fd0dcd04fe070813e8dbb122436e4ddb897205147a94cf9898233e2523c5fd148d30ce1f4852094a7180c619476f8c0a1dba29fc7750e8214fc3228a529abb032426181648e0314fc3808d4e9943328459c4d578c46114a691c5931a45355629585549aa7238c2cc88e8848f0c2c03884c51e02091a608c28118211c9e18687268f231e442da4c8b899a052a17bc069191508c617b82311ab90fbe25b83ee9aa33c4428c4d4f85220c041564d4d9f96042a457c31309a63372443c4bf115d1a3627989d3110e41a20f7c68d172240240f74d4b882e3c126a4c63d05263fba6a2c4d31049221e2b8845b13aa221c4ee4d418f9235026a1c1d51f11350627b8824910f11642bb89db1252166429389e50c26208c81f88250626134c27b8cdd0b6a26ec3ca861b8aca186a3cecf310d36038c013453788b61e72284c5ff097611a406385370a111fee57789f710c914262ff84bb018e142229bc5d90dcd0dbe2308f02864f04841b74019910e14dc193801901dd09262938619049119de30c867706421fea69fcf350f921c2c3ab8fa905f53456456830311a133ee1858305139d1d1e2fe874698e70c3c7f842f780da08c46ed823f1be107ee31e81fa811f028417b808e819f107c06744578446115a418c33b106131b637081e907a91bd618286f508f9020602080808e9b07a4215c65f0cc610ac3a6818298b7181c805901b0bed001e24180068ed313643b447c5896613643e284a89857220c5eb4c1388ce1b5200ec01d002e07ca608c59d18da321a5fdc3eb0b692f1e2d386731dfd1dbe339876e976f0c348058182975b0d8462b4b9f862206125c8c047007a04ea5b7c6610d352b1614a8a648e530c343944a47898603143734887803e006c07746858d0a221c235846d16dd221e3428887173d247e1fa8f16910f1a142348b7290f713545d64827972213745d947b3976e2e4c5e346a18d42224443f845b110d1a863508f8d10f51a8623386a08e5b179c2fa82d08e2f3044609882687df0e7c1f784aa8d3f166429385b517f614f2349cd15185517ae19b8dae8abb11e438b442b86a20d9421590048a170c3414c80d70e51126e3038fe288af1644523444986a640aa1eac5ad02c10df622e82cb88020cec26084208407079c076818283ff247c26184bf1705070679b8ed31705040631d85fd1fc102762d78ac480bb220c2f5404f98b6046c0978c728057217c43b831510c1003e230846715c1002e005800f19f634fc0cd818f1aaa3504285800f19f641cc6a1800b1a7e06646a482751a8a00ac3478f6d0d3d00ae0078cfb0e5a41cc6a18215013a3fe2005c2031aa2040439690731a86003c67d8215013a013c6a281c11a9600ac02e82cb0d1e002c7b681ff04ea0afc6a441c183820dfc6a6404f82021cb40078cfb013a013c0348f79001e33ec39690731a8608541018d510d2601746a581c11a9a0df43d9405d80560172080c72d20e6350c04e800f19f60854080849b07a904060e08d4d089235541f08100889307046a68449020207046a683dd1a9e157419841c19aa6355c7918d57038209f46a441c1a0e6350c0e0806907be003c67d872d042a027402784571ef2))) (q (q (ReplayFast.packedGroup 6 0x297408086d30e7e1d243a58431086a12a43648d5d1a9e135c26d8581034e06fc17b43bda07a0ef2204c63b0c7a28421f2c5fb11250ef6186802f1451047e017830d0ae2047c51442e98e161d5c17d85d90bbd08367fa8b3883471c343878743077210b452e8d5d09f23cea080c403028a18f408086e709f21bd208fc02f0ae22ad408f8b0d028a006458c83111b1a2ce410681a31661083655a863d0bfe0bfc375828883a31a6456e41a38b261644591856716690686172896482cb258c1728f4f0e79047e32c830d062200bc47588b5016f27dc41c82e5113d01de0d187a8805f00bc00c8311077a0594314830d0cc6197432982ff00ee329c34c8c8f06920d6c1748c990c7a18a42fc81d1206a36a4434906d028a40242cf86f903420a2203bc3e502ca0b9c4af840902ca0b9c18883bd023e18a4186822f08ce08343a484310826067c03b8031194d01de03b888e8063120c09c8031016e3eda209c31108fa227a204cc6102c900be0b282e7005e258a0efc5950e8d00be33181651a060b9c00c831119320f941de811f05fe08bc0ef8145005d077e188889e805f0b9c017870d0e8608344af402f85ce14e431e85f90da6257c2018467041a1b9c3a4874308621d64364843502ce16046a7802f03bd0f9600c830d0c52400a1decfe702cb0ef41868019023e05945078a1f143a11b40d2847d08621dc439b8a2a82cb0c3442c830d141e0ef400c830d062222ec08f86630cba194c17f8483143e28740a283e503a22864106873f0e921d2c2188f3b02ca134c0cf86f3082600c21f2c3bd061a28740a28019143e18f418888bb0c52047c2fc82ff1416184414983e51876100c233820d0dce1cfc3a5822d0d9215f451243e58c520c341de8a1d028a18f400c8311117617e433182ff0d32340c50b8a210b3e0adc24e903f194108362338a5c83a3102c2ae8c8f1e020d2410680e52012074453243bd861a0c4445a411f80320c44186840907ca0ef408f88b4877b18a48018467201d047e1de811f033e0c3420480c114a221621dec3e5061a006420483bd143e287450c814508061f1451544098622102406486e8881335dc1f2c663018233aa1dec3110cc60c34061c0c111a2283c06480c3154a1574430432d859a0b261378c9c849f0ddc7e540338c4e0b22018c139027a00ec07b401980661164188830d0cba194c0188fbb157212b40588019065a0834127432d80320bfc32c86530cba198c186831100661164018832d077a00640198459006212b455c8fbb06220c3432e865304190ef61868c76865b02c42568ab91f76102c4758b0d167205141068d5114fa2e54319420da0020fcc077820d2011097e25c8b0c821312e44344019821200c401984590cc60c3418880b11572340c00c825f1f96329a12fc37f09590426018803308b217cc3298108841b0cb47e54031806600c422c820c84af29fc1708970841b19643318ff90a3100c60198311061a196411784d3041a00c44348ae308d62fb458640318062286443280b105d22bba018cb0908b219641de865905fe095c018886108d62fb455a4031880612d42fe814509521d643af84090e8610c424e80b104be182c235810110b20a4406486db0da60ab42c1842500620b9c29d425f90ba21d4096847c84af21dc23580b116710836269831105fe083412b88ed156e2c3c578814507ea0fec56f8b370b36040212bc65913ee08341f484d304ae2c341fa83fb15a22c2c2cd8ea284af0c4412b84b9096a236a12bc25f061a19644fb87071612134c18882ff04ae17642018aef11b605141f284ab09ca0acc3e48c3c89cb19644fb8aef04be134c17f84e505fa12743e88c3c89cb160457543e58cb227dc57784d3085a1f3c61e425784be0c3432c89f70e0e2c24269831105fe095c5778a1911b6182c14881451bb612a43ac875f0b061274369857f15d5095e12f830d0cb227dc383820d1612134c18882ff045e095c1fd8b3511d2289c0a28ddb0522032425483f50eb21d7c56d840908621274784859f055a1b6c369802f05ce077a12bcb0909a60fd412b83258b36164456c425787ea0c4417f8ddb04ad097e186865913ee1c1c10684d305fe2aa4552840307ea2a8c7848ab08473130c0a28403064908360198459061a196410682390e7a328211cc659041a00cc22c86630a46067c188830d047202c412f43258eaa396212fc2ff156a23ac5148b0d15de29f40a28d5d0d8618d211cc19f09a60c4418682ff0c5208e461d824f0ea612d420181451a7e12a418a875f141610c46ae425791be239c3d288d8841b00cc22c86630cb2148c12b813b0c4e09f412f833e806700cc23f820d04b6095c313813b04be0b26229827d8e5a09e4640425f86e601840af425b88fe12b41bf8fca82bf40240af425786220c3412b826f04ea09e4532829d20ae31f412f425786220c3432e865317760b34800827320ae31f4136825e849f298c7e98a0e811f023c468420d806611fc32c873d0419023e04788ec841b0c34653415f8c4e3d5c833408f862a2312019c033061a11ec32c808e8213102c6cf85591aad023e256837f035a366469840338622054c18680f307ca11ec01981b304fa023a019c31109ca0f9423d86630cb200cc055c1b30a4500ce1888153061a03cc787815f0e22093c12d8257209600cc13d808f9b86) (ReplayFast.packedGroup 6 0x63615e81071f8602940c6834507ba0f7c71d8e65015a071a1eec0510d063de40568f7d1c763f84710434580d2019c718434389523b0a191c0a31ca10b16310834285731cbc1f340fd8c1e182c580406f873201ba054c4f10a3101be2ef81c5058a09ec1398c85007a018c6358539020e0af413c826d00aa0e4c1cb838906463b9475d8dbf1d9e3aa476d80a50152107c01a8199086a03f41ee86b5057201bc33e8344864711041f183231d8e3adc7538edd0332029403483df0f450f8e4cd8103033236f2191c3230d6a1af415c872f00de0f8c6e044f98c4e13e22f6c627071213e62298c410bda17d427c45df838a0b1401e8063020e09b402a8397071209ec13c82731dd63b0c76b8dc31d5e3b9c1ef80a5033202a40348f5c86831ad415c83408bb32bfc59c84e116191696034806500d635fa2c0c487098e053a2bfcef30291158e18a8ab28abb3ad42208eb289f33c643f944d78d0a1a82254c4d71ca902f605e8156858b009401e856b095217d40e281f500aa0e4c0ea857118d6001c25282c4887f13e4221843f1d9513e676684411da90b16146853b058a0fb65378aff05c22582162c5fb07da0b1427c8b3115de18e42948c37188513e6170895f12d611747cf44db858229bc1f6ca7914da29f422e860f1f3d08960ac86b8832f18942ae4055872e0e640cb8c8500aa13cc1f685e90c4e13bc112857509b613e46ea8e1109fe3852112c1c5032e015464283ed0c4e188413d8399007a13cc277822487db01540cb8c8507320e241f684f3006613a21f6c1c5007a00940cb8c8504f215740fa8575068601541cc838919120fb22aec29505a10fb60e2827b007a08961128e16868715dc168829503e908962bd822515fe2ce426e8e18844b003c2308ef320862c0457e8af315f6300c56741c3880e2b8a0c8c591038501be20f80350685015613d82791c0a09ec1368df904f60e24706827b072e384c02a8025073204e40cb8c85007a0714635827b04e614e415e839307be02946d08e171c1237cc01a8323083e0d0c392872300de1cec11283ed1b960ecc1df8c551ac9015613d827904e600941c48397020e19e47068dd71c260f7c02a8e05014606440d786cd094201a46f9450f95ea117457244f989a6143c27c8d5e8a1f1574707436f8c1e0dba0cbc03d0ad607140fa855f004a0e641c48397072609b42be850f0cf2034c06f8151032e12ac2b1455d89f6374a287c03d038a0e4c2b581f5004e157c136855b0712143c2548399072e00f42fa900b066a157435781979c2637e40528e0d1c2e372c0cb8e088a1f00f4012856b0abe156c1cc8389072615fc0e281f5004e0c3482f813909521b5c2fa85ef066a0eb428e84c904ba143c70c457f807a0714012857d0abe158a2bec007082220ba2b1c4e91c3115767a983ac8ab312e45714229860a298c11489528a7729d459182e112cd0cce44f88c505c223aa141c333050502f600f80bd18b514762d7891e89cb1174233898e89b700f433c84a887bb0f7c1ee8ee089af351c75d44ab89e21482254c1c5004e07d4227c30d028d112e1708a7a8893250c4a9831512e110d60cc9058882719bc39e407580ea0fec7ea43d798fa37bc0b042498bfe18640ed82490f2e331a0cac621188e23840ca84591e5219bc47688e90ae2239430983d711ba3d442bb88e31046227a1ebc621032a1164794866f11d223b42b888e50c2615dc471889f10463b4c45787bc832b311c470819511ba0f5c46d8cbf092e23b426e857111ca3d443e487cf0e8210bc10d8ac30a050f5e0ca88dd188e2384310848f1e5219bc275857111da13742d88eec832b27dc32b81950c86236a0cac8ed090a311c47084bb032a320446f83d7089e0e242b1813d11ca067c309876887af112c019419593ee23b431b866f0c9a0f5c0ca84130be63eda209cc0f0d2a22d21ebc5771aa506560ca840311bd06562fe8415188e32fc15987c90ed6238437380c107ae23742b8819511c90f5e62388e1090a04e4476819f0e6e237a0cacf5111d9064e260845d1f6906360c68193031e066470d418d87ae06340ca8dce87af3c546e2410d822e043468441239b3a048c68943bd92ae263c4cf8997129a261c18a84e104710bde52a84e1148508d65cc8bca844f1814113420d85862fd20e8cf31063d06fe65d84c3098223e20d3c65f0caa3f3a0d1c4c1067632ac66841a1887a10fc6fe416587ae31741e8411f823e2d7c2d18a00823f16842cf89ec82032814500859717b503ce2d0859f13a1030e82185f10e0502de2468448805f116409c4019877a00bc00c8659016e2c6439e8485034221aa05bc0b70cb200bc5868165077902de01780c3016e2bbc3318d03005e030c59180b715de03cc2cf81d081e7030c01780b715de198c67580c1023e00bc5958527156a0ef465b87008187196401780b7035a0ef44af82e50ff502de32c80b708b21cf42348415077a00bc00c8311061a2ad44758875028a030c1068f3b0ebe10c46ae819f0061030e0178ab5077a0c444758145082a0c3483581a3205200645ca8234816f0ef4017801906220c341178101016e2ad40a288ea816f08bc1868311003200bc1de81010cc619640618145016d030e20a88d1018627dc0dc80f310c206942408da68203326432c8bed080610542ff82ff156a23ac40b906b0346)) (q (ReplayFast.packedGroup 6 0x1c9245bc8ff1172130445b48ff8986131451648f5933623fc26088f49337130c2628b3c905f20bc4cd49c381923d024e0c46708ba290a4d7ca9d097e233a48ec6370e91240648e8901097e2e0248ec4bb0986247235ec6bd11c5266e59f84c5120125e6366814692af0d6c023814e92ab29747a08b96846b2e3c11a4945960211745784941914225023f9c7f3151d209e5bb8b108fdf209c26c87ee92770df457c4939a09a23f243ec87d11c524be350889e924303e40a3490d81d60c3c1628909828e0d6c1a4900a920b30ec25d8e2891f70c3c351814301d2402a47bca63060626ea479c8f3120a130447d48f3898613145a148c9918a130c53648bd917a27042c989c2917b165c2d08a9e9167348c6798b1e803b042c0a3801d20e1228617089528ed71dac54084c511911dae26184c1118d1da63b584c30ed1226e56a84c511c5208e4119053130d224e25b84bd176509961328260911f103c78642fd8526088c0a282fc911327841838a268a6718142994885898a12e4541487f8656051a43ec30b13b52176314853a90b319840d881a70cf61aea386c4c30e1920be26184c111ed174e2e984209047130c25d88a68d430c2c49445ef8c0e091418780df0bde1a823fdc2dd14411fce25a8a988fa30c4452947c58072062a36dc2730db51f0e18089528f4b227c4a9814512c51b3e36788b9097e28da3d1c45d15f91e5e597859515b51e2e44b859710ad1c463888b4f09822df23b8c771170212f459f477189762d4a39ecef30e791dae4b984c511451da626088a08aff3cc4331857e8eb314bc29886cc8eab17943a9c5f31f991d2631c89ae8db709b413044e589ca1b6a39ec0e51fa1114623a84508e772b342d189d282bb365471f815d1cd5143e4eb830b11bd0c26184889e801f003c287473786620f4a132ccbd04c91cc6175889e8e5f19cc022472d8e5a2dc4232887c8e5b11ac22e88848e4b130447947238b2a0e7c669471793b60c0c5564711897612f459d470d861203246f8470189ba12ec3c0878b018230d206cc34901b11be62d08c4c8de73454182830b138d1bae010801b03e508d611a8bb08dd312ec26089788dcf24b449c46dd9ffe1f2236dc98308c2261a366c0ed0d990d3626683610302052c1a680e486c313342068ef301ca0d840a746d3a0660602367c4c3117904fe0d8813e848f168c12346cd81b6008a363c401148d1b0e2cd83448d7b0c2451044ad8c6e255222ac5db164903c61868295037a115408540b5816a03c2174c305062a3d6c26c814505d21f22239c47309591ae633983f90d6b132429146a183621aec6258bc7007204d20adc15b0c6919f6264867c8223380469e81111cb51a5603887168d0b17ec4e64683861e1b3a1b8c77306e23382299c40b0a650f2e073871284cf055c0c440978622099a022c4cf1f1a1b7407084890362029c29180450796317c04b467d8b5e126a32ec1d51efd18ce0ea8c428bbf192419d855b0b9a173c5e28c828abf037c31842f789820cec17b85cd0b9e2f1462c455b99f21b620b2c49503621eda03fc16500fe006c1d842678b5e01f413344fb8d12166481285b689b70a54186810a895307540d444a78b563c5a221c5a71e2d10fe31d8f06886b05ac0d9420d841a25146ef43e3880237c2113c5a7044d0ed61da84a687bb1d2c0fb43bd8292060a049c09320c908e6182823887770e0c0c143b3860a3f5a1c1c5f518f505262fa8148812f06143e18096868b18ec8114343887e380a191c31100fa16bc13442f78b3e1cc2162c0eb061e405c81842b99bea0b0c744427984263482112c89b1bfa0afc6f341c78b262f9a0cdc43f1c0106662638dfe831b0c0c18288b282a3389c1618dc6817b18845fc40a7899e053a050c92f127501be486890909c2248202ace8b18a5014652082f7149100f63778c52801b09e41cb806f0cf2009402884d30a420e2402a8c89020e0e6401e81c5001a15c42b0856b0ab6157c0fa80e701be065c13680bd014e02840a882c11d91029e0a880a7031a13ec615833305c208a41de418d8582395a0a8c44307d90036012838900aa01442698c8903360e5c0378107073219e41c981c5007a09b4642827b057a0b147e180a107c2029c221800d0206029405186bd1ca60ae472740a7814e029419140a787c2066c0538e3a801b1e8c0068382815b01940358d6a814f019c77a4051814e0ecc1c48397004a0e64037867900aa0e4c01e905f038a01442b0856b0ab6157c0fa80df055e1ae40568cf51dba364c2fb83bb20323ba2056c0ad02a2351c76f83bf1b2d054676d83bf1b1102b673183bf1ae5014605383b307120e5c0378025020e0e6433c805500a20e4c01e81c504da3214139827904f60af401982c501420d0c0c680a51dae39b47738eaf1dbe0f7c03483bf184208946cb40a19dd63b947348ebf08823f8405089fb15fe3df450d86d101ce0542053c389072e01bc1cc867900aa071401e826d015a0af4053827904f609f401982c51dd63b947348ebf08823f840508aff159e3df479e86d102a3003c7b640ad80de009402a803d038a075413d8279190a15c42b5857d03ea039c2788ed909b63772053c26d071201bc0128107073219e402a8051057a09cc13c827b068602940c68ed71cda3b9c757819907be01a43418c21014e02b40ac81511c81) (ReplayFast.packedGroup 6 0xa6631c861105323a842138d810de61b52213c2991d42071c31c861105c63cac1d9c2e107650a66171829918ee09342af8d810c2217e431684270f51157e14c82e318ee0eee0f48f88853318e430882e318ee0a6445983bb16222b5425e87170da90eee308855f1b021bcc1dd455f8c22350c7cf42998c22157c6c083bb0abe071c63b82e30c5214ec308862d0f523e7c0ea8a8108f20a622afcc770c22217431687a90eea291c171404d80c201321ddc6390bf218b436a87a9118e23c21b1c1b10abd0936073824c85330c342fc80e716e218ca14bc5ab061e042c2f98299052e05841a783630045062e263848901ce06c4187818b0776245e01c8136877b198c3308f8a86cb35f41de836520091d365d884b9122d1ca6073874f0d9a0912350c5ab092615ac1aa8f4507ea247c1988f93073513b64e08a3508c228da1bec4c709121d341c9814e838f18e430882e30c5217e41be81c709da1ca463b89a105c225b41f6833312be1644261845d0c5a1b543d484270d41284625a88de940b07a41868c2902160d2c1ae900a93430b8c48dc489098e039c63d8d7d0bea103c78681a8910b246c1b090428e5315d4276c6290a760b843948c7706fa184431485f9134226ac27685290b2618e4442888f08020bfc6a48fd711a126ae170895e934318a42fc830d12be13b4447c5930c7208f42008a99144913b63d4862d08ba0fb211ec5290c721dd47f78c43051a08f20e1c4ed03851ca663b81c70c220b8c31485f90912131c0738181029e0ffc2fa8337028e0c3445988a105261ca429d474d891204ea394c6390a523d82213c741061a07a4614810b02860cdc14c82970182038c0118427069e236c5c58de915991c0e1af87030e9e223c62b424d8e9a07a45a987291afa0d9480541c786fa0b8c63b861105c2071c0a68cbf001e18b43d4824d0f5e0e8c3d487410c5226841f6414d81ce12341ac814d184e223c50241c785c626ac0078cbf0c520fb431687a70f5218e42fc81c711660acc17f8ab910f9071e31c86290bf20c3429d81c712bd26ae073848d016e26ac3d48eef0c5926ae3ba87571356302c621833703aa28124d0c1e913421ca42f98299170126860608f4116fd231e31c82b31bd232ca319c5290c721dd47f78c0b07fe2fda1bec2e306fa06c463b80df092604e2255c0df099606c4187818b0926142c09b803907ea12aa022c65900890eee2c08a1103c20eea1bec2e112ca0b844d0800f0c72184417186290c5a1ea43ba874106fa2df4319895f162a165c653850b125118ce31c86110c5218cc58a85930a7518ce61d8ae7061e18cc0a1437d8c222684007862d0f521d0417086390c52257c1be8ac707da086c06088c6958f191c1d948c78a16329a1bec6111342003c31687a90f0e1dd4171837d10ba310c46381d51f12418a1bec6111342003c31687a906fa2b1c57b437d93420b844af864905fe1844007862d0f521d043d382dd0c7217e442e81c706f9142e0f4850b0e5217cc5c0c29717fa0f525bfc95f0ad63e145744b7d8182037c16e8a190436286a563cacf19f22b824d0ceef13411b6636c8ef1066e1dd43ab8c0b158d268617180e10c2218b43d487571342029c19b8daf158f3e0478889ab95aa2c4457b8ac71609268624682e28d0726842cc89aa858b0b143414759a016042a353c28113a90ece4b2895f1252254c1818b14858b0b141a88ad8865f227c4a983b312bd093631c85f9113e25943ac8928813b0934197809c8d071a0c07582c500961a9a5bccd37209e07644d9437d9436285c1be8a1896ef131c6814b3d967a12f45bf4b0390fa22cc7eb88e285fb2c0c17e8aaa918f164c4634a898b2a2a225b8c28d02152d6e31c876b056626f62cb85951379231e7cf85291b5e075419b858a910b2a7c5124345910a231c1a288ca8eb3165c62647038e061d646274b53861a301463683d50be6080a365c6cb16211b362fa86cc827f122409f42f788ce0bda5a1c6131da52cfe2cc8c3e82cb132c0b2444387f2110a056c06701591d3e206874e8a0b12ec2824b3b8c7a376a4e4c63913911bd62338f2280a718f437a401580a6005221cc637087120c62cf8830962b12ec60940cf806a033a396c72d205d2bd62ff8ce6819b04940664ad99ee223ea2c5c0970b160f623f3cf370b261b2c3f34ac381d6314255cc1c715152ac641c830b10a52ab6462830b13752a7e4ea830b11b9071e29481c6953b298c18288c495332d6c5534a8f962a2bac10d8afa838f100481381c69517274c18588da9507236418589d095032a042ad8b8a95032a8c18288d891cf2ac418288e694ab284412c4a53898e19cc24383fb015129467fb8af08f471e8c5764a4996f22c5a523c6331f11290e1878142921f12cc25f890e919f233c25c8a988d9b0a5c3668bad201529061f485b8947b2a2c516c4bb1f5920d641a8864944b2b847eb88dc8387070c57044559bba1152508c35b06921b347798e92940b053c3318142860f24d4183892894030c0455749cd9ce6288a4cdcccb1431261e7c38a2092e703842678b9e92332464556493998ea289a48cc30511c520d62338f688dd31ba44c384bd12e520ce0738ab88e6b20d439a883291ff101c2708dda8897112c4b648fd851a3c123a3c3370e8d22e645c84bb0986246245ccb7d097e23f2392c939209a))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc54841899efe07541f285f90b2618e41448529061a042c1468a6d0312105c315822c829b0a4c2fc85930c720a1c1bd814900fe0532149c29318ee02ec03f82e3153a0d3e23f81b101be04e2149c6290a760d3c63b8efb029218e403f859305260d8e36a8a6d08ba29ba149cefb017601fc17185f905fe0a4c5368a6f111e328a1a7c07f14ea01fc22a8c771df6052405d863905c617e41a7828706f605321a7ca9d005f06c406f8f8903aa00bc7cf429386c623da0a6ca6b188a29b20a4c0bb05c631dc0738fd10bea051c17f8629029214ea05dc07f05c618a40a680bb052628f42138ca68533233425c8a968527053403f82e3069e0a64149850e853302ec03f8299145a113214cc34f0176053403f82e30532039c77d874f0e5226bc7cf86cd09510d3e05d814d00fe0b8c31489051c5212fc7c088c48177053403f82e318ee02ec213850f069e0b8c0a68c7701760cfc03f853d0b5618e42fc8a731376165c14386f50daa026419b860d14ee14b42b381611286112c53181d50502090219fc30d067d02ee03f86390bf202ec45e88f704a6153c42e8c4300fe26ec0ec8942869f0d3c226c07f14d902ee03f8a7305c601fc0a68c77069e02ec536830d08ce29d40c4c6390b263dfc36a81d50b9e050c0608df081772a74186807d01be134412280bb03110d3e63b834f0299077e2cb89ba829b01fc27d807f029a143c03f844d0abe18e40ef89bd0daa183403f856b14ed077e03f844d029a157c63b8639061a07a46148143066e03042c18a8d03be2a122c1cc29066e01fc31c8a6b14da165437a455f889a01fc1718c770a7b2a741dd88f68a1f29cc2338a6c829b0b8c226814d18ed113603f844d09f73be4683444d80fe13ec03f82e318ee113454e86290a1e14f20a4c0e71efe0f940ea83370e2a06a433181488a7b18e42fc8455050e0e9c5358a751376298c5268a708a1f0c3438a865d0a7513ee5398a6b14ea0bdc536444d80fe0b8c535844d14e911562c98595150d113653982f714da3cac5378efb08c21b62213c0e70e050ece59e84c109762d421a7c2e30527039c05b424d8a7a1754212407f80fe1fa211bc45d0ab508a62008504838f169c126407f8452071c17186290bf231dc14c823700fe0b844af89290666228426182930f8e0c5412b407f80fe31dc11482e309a2037c187834f036206160c28f591e890d3e11b82e3045231dc03f85751eee0d3a03fc23705c6071c1148c77053218e4308855f07660b844af807f16061f2422a407f89921bcc45984270cc20fd403f4427865e14a431c85f91efe1b540ea850f11fa042a1d9cc7704520b8c11b88b3069f071c14c86390c220eca11bc2e3038e08a463b8019046e0cfe0f4829701c6034c636834f0eb10a5e0f485af03060a5c2f98e42852f07a40c18bb70be61c8211bc6290a760b8c63b81c704520a6414b89ab046e0cbe2618a10846f31dc1718229038e006414b85af065e0cfc308829913560fd42c185290c7217e4213850f09f608dc1bd844c8b070b841498940889b14a426485af003218e46218c0b03aa0cdc08583d10bea0a342f4839d1e4a1a74269844c89f714a431c84fb15520a4c11b450f8806105c55488df060a0f9227fc6af1241109e2c98426867f11fc00c86070d7219cc5e385e1063e178c0028f25067d109e2fc862d0f52109c11e44fb89f62c2a213c7a90806109a197c2e3038e08a463b829705321844170862912be1acc29d85930c7218b419787a8884f237c0fd8aa88533133479a4297853207a414b42998c520d8c795861105c214ec7c4896512be07542338f9e849b13241fc807f80fe3c6a114c2e112ba071c1268c7709fe0b8c114850b053218444f486390b060b842fc82891dee0a1c1d383a30a1e15ac21385db057e188c4b44583838e093463b82e30452142c379450f8c5213fc0e3824d18ee0b8c114850b053227a441986390bf2160c541850f073e2a2c54185c510fa0cec3ae450b88fe06c406f830f122e1aea27fc2e3038e093463b85ef09fe20cc65c86390bf20b84285896312ba1c8c2b389688a1708a475085f909fe09340e382e318ee20cc2f78cb90c72094c2a782e10c52142a27fc24d05c631dc11485ef0de50a661718833197108a663b8a0518ee08a414c863905c618a42fc8cb509fe32e42c1c25305c2153c285c53b12be31144ae422984520b8c63b80df0a16157e1718c7709ff1844314825705c214ec7c4900703aa3e7216ec4d305b9109e5878b371e962cb216ec3e904950a6614c824d038e11cc19b82e31e5620cc1ac82dc8783131425b88de85bb0b743b087fb116a13141f24299849a071c1718f2b106618cc14c42fd8fee289a14cc2dd141d09362af82990b06093475084271b020b8c0e382990de60f0447089d90c7217e415b849d05f90f0675084590c7217e416e82b7050e10c41d083c101ce3cd438d866312110f0675088b5142e26cc03883c1066e0d641f28a208783116438d80c1143a05a41cf84ff0781160e23389aa849b1c5c63b8427038e006414c86390c2217e46c0824d05c2281483785930a520f947bf825303aa042c1468583082e257a126c45905c618a4073824d0e360cdc1f2853a8e2f109c11446b388ce2592114c62904520cca319c3010d65109e14c842708ce157e1708964884f0b8c0e38f2b1355) (q (ReplayFast.packedGroup 6 0x19840b0834b0e26236463c85751ef61bcc0c185f90c5a2c2439289e914bd062e0c5857511e23f220c5c629123a00bc0c185f90de6062c38988970d3615d433086590cc63dec0b087690fee0d2c1c7838b05120acc46c8ef70f5231e431688350a32134c1d3882512d10e9e4c6845d1329062e379891d030615d44b888df031623d42fc8287074e20f4235895e907b212c41e8849109a115c41f48f588aa11ac4dc48d991b22b1244bc5310a5e225c38948df8de6247460487a911be257c7eb889e91e30bac438886f032221ca0c1c359005e0a540c180ed01b62dbc3708160905f118c50147258e4a23cc3b4882f032223d23c5c98d03b227d222ac78b0b221152450c8a112dd238614a86a291bf24a42cb896a8d0707dc582442b88561a0a46cc205112d235e0258eac86e319640a3422384460dc2467c85308ca27520ccc679033123362628632918f1ae43f748c58cc23e9245ecf7f166122864508b348d8b17f43628cc0912f034c071802286e30dc4621483b90763e5a059c1b1016505f6656817c90f721ec44b89a2914f07647bf48a18502278a44ec59b0b322b5244bc59b12f5224e4498913096e23e2449c4c509722d2a448c59d0b3224c2447c1d90c65220e1058c85208914b619d8ccc8407080c186810b03c214b243dc59f12f51fde3fb89330b4625f2431c86308da11844224863931e119442348558966229241dc4b3097a25da0c5c18b0972130c4c248378b3a166c4e8483589ca26744c9845b1315060e1de81828ff718ec31e89ca8e9f1d3c4f6859b140d1d36487874c8fef16742cd892a8fe700bc7fd453381da14ca3f7c8eb060a2ad23f4cb7316f607dc5c140538972014a3e3cf9504a50f161e2839a8f8717f457347b3898e02aa33fc5fb0cfd1e865d28b8908b62f323b5c5e71d25068e5958add03462bba3a7c5a30b3a2da2371c5250dc50b2e31687a90e821dd47cf879f17462d841658b868c1b17e415a86d507e2173c306874e86570cac798432985e20ca43cd47619516117454f475d98f21b522aac5270aa91d3e65f842315d106162da83e903091ca62cf82b68d5f2adc18288ec8aaf155c58d43f790ea1abc47543b78b4e0fdc1a983b68e4720ec25f88908e430cec41b8cd08257130468641158e4204ac08a8d128e43346408c8dce8e2f3ac420f8db68d031a044f147158716148a381c0ed0cb9046e096811b1b9d0e9607683a48db3020c13341239b9e0b0c723410d821a048a340c303156900b601689d886330c643de444b8d02112c5ee4315960229bc18a8aa68acf18dc60b455f8ace157a366c82516551b165c18b8d07d62d0235ccb8b08ba2a62225c5990b3e2da2197c44b16f612e44814189865e0622097c48901ce04ba359cb090da9177e24781810cae3ca22e2c5c510fa2a0c2ef8a8a8a231454288849a8d5f069458c469d8b4216644f046958a4e2252340c59b0b322d7a32ecef314a9192629386328707131478f412f8706051a08bc12f1c02045c69e412f823604bc68946398c7204a40898d128c73373c08b8d188c6717ec64f461190d2136443545ef9aea37c22f0c63b0c7a2af202ecbb900b916567ec8bbe8b0b22545c4846917991136493844d16d60c2c34a45838b0616742cd859913cd160e2c189ff0b462d722c1c59f0b4227aa2b3c7ef178213545d3455f8fde2f3a285c88318562f2426a8bae831b063467d88d689f7142c27d4559861601c480a442b8b2616444d1436588560d922a9c14b0cbe058229ec4e1087d14b680589788a1f02547b1450b8426085c69d44fb9a5e087c74744ab8956084c10b8d38895734b410f8e8c895312a416182bf1c0112a63d08e9688ab225c2ce8854884f0c1447f43c1843e087410b8e6e86c70f0421340c5818a0d8a226c89d17ae0694493444b898612d44894427973a2f5427087b287832e4c43d87b2877713745a14363898618f41828df08347149c0d1434f91262d1c2598b4e868b13c466c42e38a56209421e855284af095c5734297898e053c3b686c518de01d2149cacf08ca218a12bc45d15ed077e1e08ad1097223620c5c8a5096a228a0c4c55911b506163ba878718163d542c2414d914e12e44cb41498c1e118436a40bb906a11b42358ae480ff1f0c49a402f80fe29e4017807f029a0614464402f817631dc1718149005e16ac0c2807f031618e42fc856b06aa3d1448f839d03122ab44e28287074e3c4a0c4c30d052e01ec0698c6c829301fc0c58149030a31dc0a6802f0bf2112c5028aad16b61e4c2db89bb0502250a0c2c2e3031202ec0178c7707760c3c28581b101be132c0c241c787ea2e6a0c5c575005d06260a6802f017601fc1718c77031606243b586a1067e1daa0c5c14d0c7201fc0c48efb03162ab40ef8362831731dc502802e831331dc01780bb09560b8a0a6c02f01760b8c48d8c7682931644544402f817631dc0a482e3005e01fc0a6834f119100be171807f0176052463b814d11920b8c03f80bb029231dc0a687f318ee02ec1718efb005d053625886450c9217e424480e7029e0cdc0a688cf1816153c05b8344829b3f6c0c5414980fe29d405d82e318ee052431c807f0b2614a414983e51efe0cdc0ea8f89029a06240e38427089a0a3422a860b04ad11562fc8d4b0da9113608581a90cc21964071891f0d0202ca213c9bf1526) (ReplayFast.packedGroup 6 0xc4403e85048dc7177435b84e68d8f14e4314857b0456075405b80e705c7404c80182e30dbd08ae11582f70b0f0a541048ce485ef18a416b900305ee403a115c22b01ce06f2115c62903aa14e416b9013200608ac3078461097a139c31687a90eea151465486b68a8309d416641858b32061220dcc991efe161c597403382be0dcc01942a58e821bf43ba85fb0a8220b4152841b1fdd177665f85990bba289a204ccbf0d6e003c31687a90e821b5431e840905562a9c555821b154917764748afd13862bb206cc0d9206d143e57184b315c90e3e1c78c9689db178c2ee44e589ca0b9c276432580421f8217dc38b1935067631b82b7093a10c415987c9028a0c9402982fb1dfa059c0ce850e8c97168444745f384261e6a2edc8c1098628ea243c5fb0566216c20481dd0ff50a661a98236852f0a6425f8296829b053425f8854852f12cc465423b89ba241a11bc487052d049e026812715aa08dc0268127123108de0268127046e176c11d889b10ba17e4592863705661ea457b86ef2042095c1e5886c8bb7176c11b85a3024e013426d89da8bb70134093885c86d3259c175886c847701340938629046e19a429d4237809a049c103ccf11441049e09382ff005e1a6c35b81268387183c11b4127805e049c0e18205079632e40e1802f024e08141e587130182081c116cacf15be1a1c5664207838619a401742059eea25720e1c127194901de03b8c08824f049c6c08127005e070c102869b07960c34334800f0b3e081c377878b09cd081611681270b3e18a431b8205047632bc0a490128477287c0a48a1a840b17e42cf863705661dfc01786ef08b2070c102840b1f961bc41b484d30c960c4c16681f904762afc3cb42058c6e049c2cf900f067608120e1c1270b3e00bc71182950d363f2432986630c6e1bbc2cf85f904a6153c22c80bb0bb6218c17581c310d5176e20583f30296149460c456588c2219a0e1c14910cd049e0ef802f024e15940e183cb04591596093802f0b3e08b43348af1128a081a116c62918a5070e7e48127805e08b40e183cb024e131422fc7311071049e017859f045a0a5434d8653038618dc2fc82530a9e117c15b84310dde11641e5830d119e049c1758bf103b2219c4308839066e091c2138f65052e2c2a093c89f108201c4093445f88e61b8c1f941c3997200bc11686690c6e167c2fc82530e86153c38980c10d360c340e1845f049e151e4e9904715d5117e4b58c4512bd096e31b859f0bf2094c2a7845f13a6257c6438ae8849f0cec212422d83be151c31b859f005e18a42fc8ffd045a093c809825b05ce227c4a9842712c5096e31b88b5141e109c50e422d8c523ff42cf802f0dde116430585f90f2e096c31b82530a9e0a2426385271e3a1e7c19b814b07fe08b415188b5141e28742138a1a8a8f167c0178cb90dde18dc31485f91ffa1ba4807852d0a6b1e5c003c27d000d117e31b859f0bf2094c3a1852d1275115e293854f0aca295c3cf422b84560b9c43d43b38c6e1922093c12d024e05a2103c33b040d08ae11583b2884311ac37743d58a4e23321d9ca590b3628ba1d1c5350e490dbe30a870080ab0154801434b88be1b1a192c30516750b8e2c9836e85af329456e4261898220c2115c59f1461074e14082468323102c3138fcb1e023f3406ec373201101e62698c32809b15ac0c186291ffa013478882e2809b060c3148ffd009a01e4171822b08b2060c314900f0dd2119c31390030ea606c40b0813d072e069a026c71100f20b8c11580dd0b5a0c441ea804d0db617947d486e081bb060c314857505ae403c36f8c5320c6302437787a909821e1c06e8ada80f301e417181d3062216b4115818306960d7436d82610dd101e60c186291ffa08ac17181d30aea0d741a583110b5a0cdc0c1807903221b6c1d98261a012299203cc22b05c6074c0c18079066e39ec1d942058c52403c37a900283a7060c58481d320c618ac22c81831d2a08ac37485f91cf60acc19241d38306418c5848e95066e39ec21040dd9546274422b8ad680f30c442d681d30db60f542f285f3062216b4130404d80f2037402641d386ba0d2c80484930c06151c1bf84f9040a074a171c5db045615d41718d8105ae0e8a41ac40b08f20d643a985528747060c31483a30ee21146809846120050e8e205862708a10b8e2ba81830d6e2c240ef818305ae176c5bb8c790c5217e4359828705120e8c77b86df2026314c171879792d20b9c511477d9fd2289a2edc1830aea0b5c2ed8cb90dd21dc635b803c8bb7060c65c822b0bf21adc584857505ae0acc01e84590c560c963e485da85af0c943cb42078bf2081c3d4862d0b963ce2103c741040d098616b827504de0982388c1831c45176e3148c530e220c4c2ed4711906a337201ec62900791ba6807845d20250ece314900f2026314c3be8c3083231dc41d98b570dd2064438845cf87260582210c5f90dde0ad436a83f10b9e108460a8a3e8fe31da417388b68e4b0a6c77f4715871e1c522e9c38b0fe10e9e1cb813c8457060c63b42078ba60aca0e9c22b03a5060e5028183061e1a6c01741838ad6060a0c5c20719c9060e0c1802f0bf21bcc0c58713112e1a6c2ba8f7b0cc21964331816106960e3c1c588d9074e251431b872513d2003c15985190f9220d62698c3c874f00bc0c588970d36))) (q (q (ReplayFast.packedGroup 6 0x96e4298841190e21ba05dc0f31f9218dc01e80bb08be096c3d48c09058a0bac2368964858b214c4358841156221c425f88a684b717ec12d82eb12521be44b2425b8bf6214c37c886a8177096c31380f303123f2414a803d0a72127c35187790182011c01382cf062602ec60487b90f5218443a082eb0507257c52e896284b703cc7e48637007a17ec1918c090f521ec4217825b08be0a0c2d08c4d1f562592141c9d513b220bc429425b81e606247e4832318121ea43a0860b052a127c351877903aa03047cf8a8e8317168469541899c4603ce0798669007a03cc0c88b090316333c0c4812f19ee168431985270a69062e0c580f308fe06c409e8139007600ca0c5c03d01e606448078629200612ec233812f19ee16840c541c39a16143a079c1c301fa3ccc01e80f304b619142d089d313aa2794456840108ba275c4e3862d09c23e6a12dc1c301e603f4799803d0bf607ec4a287610c6e08ac0c4828706f6151c22e89d5208e2bea115c95f08ba25820fdc03d0c5a1ea4115818903f508ae4af892f113e25c431b8fd683f70a0c2fd81d9138e07ec45642298daa1bbc3a441c381e6404c374803d0c1e18a4097822a8317418c27340f381e600f40e1818b016e3d0c1db418b8c5214e42bd80f3091a0d3414d818a83873e04079412f8a722de2079c03d025e070c7998cb9024e0754079822905061d844a286370c66149c2b7825b15ad08a665c812703aa03cc2fd82290ec2251431b8f1f0f460a8c22e833b159d0a8e46d89d3159a3dbc12342838de6139a114c12703aa14e42e284e6838704bc0e141cd987e1a7c3b983e91dee351412541c38c52404c16b81c3201d04be0e68489098e08a4073812f029e196427885d28453073429c803d045204fc0f88126827f131c0d880e10f8a04fa114c1cd007a01141418126839b00f40e68295058a03f41e580e703aa1bcc0a386631612326407986d51f463c7a0e6c03d0a7207c4114803d039908a6114856f18f20bfc01e862908a203cc31687a915a6121a114c22905fe18a401e85390b060a8c0938ef1066e400c80982d708c212f430786a8854700f4141c53903e108a601e853903e2073609380e1099e3bc4560819786b6103c36c410b8a7215ea078cc811915025e2d7809704ea01ee00c86db059900f601e807b0a7218a408580f108f60ddc186869b03c2181c0f384f881e3189c14a857b0b5219cc1fd818505a500f601e858700f500f603d803d1f9218dc186869b03c207540de82950c52042c29c857b0b5219cc1fd8703030a065c07882d30bc619f20cbc295099613b4169418584f609b42e340f1840a167c06081890d5e18a43ae86330a4e1cb203dce23007b00f4334803d021614e4003862908fe15ec0af9011024e01ec019403d81e215bc085803d01e2124c186869b1e6606f41a281d501ce03040c28fe50d7232e47bf418598f21a2c1658f9f0c8a0b8c57540f1821614e431484930af600f40de80f106ea06142d784c907ea0d1c1cd83d10cf2145c1414185807a14e4314830d0d3606f40ea80e701823ccc0cb8313039a08a430581851f3e156c4778687168908a647982d10e8a0dec6218b32839b2c240e68944832f065c2bd41cd8c5614e44f8818508ba23bc0e68f9d1689073619d86b91e3d06167ce8aea807b073437482290ade404c0e686e9201e1004307810b0c5214e4316855b0f520b5c3c385af09920bdc28286df007a14a42f5858a807b18a462986370c5a1ebc344900f0ab60b5c3d485fb0a72141436f8529030a3e7c7f782fd0546176c01e42f78c52404c30781cd0dd20754115cf9f0dbd01ee03d83570a3908a608586290a7215ec80886df0d6e06242c9803c839b042c29c82290ade18a4115865b039a049a115c4c709120c944ab873d2012062a114c10b0c5214e42bd872f046e0a6462981270d6e0cdc16b863703aa167c0ef8f1e821708ac334822b061a0a5408581d50c520bdc11484d71f92182c7cf83610379027606b809c86c318a426b8fc918121ea43a080c1151d08a6114856f04560bdc7e4832318121ea42a6830d052a042c0ea860b1f3e127c22f81bd018208a41b083b700da244479b88e702d10d867e4832318121ea43ba849f08be0a5408581d50bf608142cf84c503f61e7c557432390c60bac2b2886a85ef08ac33482290ade08ac0de80e7061a0a5408581d5018231e4007862d1f3e1ea43a08a8e85c729747a08af285a32554578422b8c523ff429c822b03220bdc0c8848302be00c4191809704da1502018c1b50061057e1928b9102bd08ae314822b09ca404c8018c5309ba3192115c2290ade18a4246822b1e7a179c2fa82d12026400c63c831308c218b43d38ef70376314a115c65b024e075431482e2845314e4314857b0c4a08a414a820905a508a671185390c5215ec003822b09b614e4314822b0d8e07342d78361062201f427286292026400c807860f045218b21b0c4e50c52404c801900f0d6e183c31687a90e8217742048c62839b15ec2468f3d0bea0d841d181cd19c91b1e11581271e660bdc32dc48d01c23bc41c9813a85cf208c17386ce8a0b10ac173865a88370c4c5ba422b8a7218a42bd822b0d8e14140de80c11e66075465f800f08361abe5c58a990d0e1aba282c00f0b5e18a40ea90132006403c3078401097618b43d487410dc6) (ReplayFast.packedGroup 6 0x25941248b16802b005424b85710af2028407780bb165a028400a84970af215c407780bb144618dc0508015092e15e42b880ef0176105429c8b290b320424018815f012e2b5c500812b86760932084c5990c6e2be4200845b09ba1c340ca8a010bf60934095866d066e296c56b40bb817604bc29380bb045e076c20a85390c6e09240848afd0062057c04b8adb12720b2a084c6130c6e149c200845b0212191c15287c919d1042630986370a4e18cc1508188817725a44b884150a7225b405d803102be07ec04b83eb12b903be00a857101de0424511801501de04242bc812f9456092451341098ae215e4084819115da2bc41248ae88213076c31084971e52195c2b88579025e2cb45748b290c6e166450081091e3d04be2bc8291025e2bb41248af085232c0457e82498b32031a097c5270af204bc117cb370b32150c1bd87db156d04be2bc863709ba2d0c11782fd05520a840978ce2845f149c0ed85790c66167c56d8ab3016e303414880c1025f0ffc12440ef802a03bc0c8895e81df15c44b485790ae202ee4b0896d12e2166409782c4802b18841a685390af240ac80d8015018a031c2b880ba818f184c22b87950b6e08642f94015814203bc49a80150af214e481580c50ae218dc17281db10de149c63f8632802b0d6c2bc901b0a7240ac11782bd12be031400a857112d1005642087e30fca11a40638015054e0bda00ac6130a4e18dc2fd8289049a37c43198321067a0ce420280150aa9080e46985d50d0903be050862101de0a540de82030042122c1a48f290cae0e92077c6210a7215e42458f292056406c06286570ae2036407780bb0c260ca422b82191ecd03be24586211e52195c06c80c50c6e15c432685790a7240ac0778c8f07e60cdc292807f0d0903be29c902b06b617ec077812f926a0a9c14d40ef818a18dc15987c912c23d444b440c592e23fb451540bb90de0b9451140a1818a15e42b8812f01423ccc1ab8823120222e460880ba814304bc06285790ae203bc05083071492304457484bb16250c1e4af84bb12c9028606285790ae2125c09780ef014214e40f8828b0322191414d8307050239f41b08c1116250d8627a84e91cfd0c1e58b84bd097e2b6c7c088e8853725c44b0896512d21e647a840efa03a06444ec89e113ca27744ea83bb1251028629c80a1096603ba097c621018a125c79486590ae215e429c837506c204bc14a879d05a504be183812f0a7207c42d0828b05360dc431b8c8d074625c21b8c5a11e3e18cc2938a23165225a40798281083e39f21b0c621018a125c79486590af215c41b082950d3607541b843758c42031424b8f290cae15e414585710a720d5c0f8869d06ea04bc1bb8307860e222460889cc86ef0ddc1c18637191a0e8e1408b36870718cc093852714450dde49a89710c6e049a1bac57906ae15c41b0437186ea27821b0d063025e279431b853913fa19244ee40bb817627bc26188b086af0a5405e80e706e10a6e4cd8af107662ba2077c6e7125a07644da40c586ae03bc2b8857905360a543108539018a3ca432c81810039031631085790a720a5422c84810302007417f8cbf0a7227f41b0837715d22be44728aaf080203121bbc5270f3e18cc3bd863d07e22a945538bf311a1060614a88e10ef203a40c0437593ba0ca44f2436186ee21ca14dc57120360a2c1ad853903e20a6c1ba837706c20b941408a1908d239f214dc48106b6406c29c902b0bf60dd41bb82e520c6286450d8a23145612ec0ce40ef8c4214e424585791e52195c32c857101de0a54798869b01da060601382d281df406c06c837701de0d841728c11144503be4b8832912d103662fa829b053a1b4c0c080d901dd0dde4208853182221ba1bac307125225c4420893512be168431b850886c3336c4d9435b92ca287c172886a86af1884097834d852a3f321a2c4d913290c961928279878209e468e43258432083c10e8d2686330c643114301860228a217bc6470f3e1dcc3ba8ef70f2620942da85b709be3d32168c5cd0a521fac37f42cb8bf6130429642c58bf616640ce40b39f7202cc1974293896a2c32126c5fb1e3e094c155854f0e86093212dc637203d08f636e8ce883f7184c2cc8c2d115e1e420eec6371489067630c84dd0acd06262fd8782824f07740c581099f42027a079c1dd013d02ee25d8886813f17ec676403d807a03cc7e4809f08be04241758929125e168405d895f0986108205dc03d013e0424175892f01e6117c05d812708e60cdc4b1823d12d5049e01e810905d624a42d0809f125e03cc22f8fc90c1618dc4b084650daa12e44b1410981e6062404f845f017613cc7e4860b0c6e00f42fd88530fae1f544208ab10b420764093810910ca130c43086ef1e3e18cc20f84170bae0674434410988e60cdc0848f1e824f00f442985a108be3f243058629024e3f740fd412790a621040ec85a1156218dc14a8539098e096c22c812712ae009c16985e704b23cf419b83830525096e42985a10c1618dc08486d4847b12e41f241278d36049c32c83f50f65027e07981891f920a5401e8539093e1a8c3bc81d50182011c013825b0c4e0b3c189809f05d6257c4b1846b00ed027e7e4886510d2100c04f830f1f92182c2fd823d10e1096e01e86291fba0b4c60486250f521dd412d82eb12be25844b485270a7d)) (q (ReplayFast.packedGroup 6 0x1e144124041833a2c7201ec577000e3f8a00ec5ff127900563aa8160802717f42ff8a38800f001c33480070b0e001c00e8f3300da005401e804103aa004c0de80e7018a01243f7853902fa2f0c02340498b5219cc18684c909da0d32009c041000e0074799806d002a14e4375801301c6039c2bd8f4306f20124264836709e2124c1fd804a809314e403a8367009101d61fc85a71e35012e7ea8cee80930de42498074808f06fc78f86330a4e2d8a009c0470a720054003806d003a0a540a3857b0cc6196427885bd0025011e29c8015000e01b414a81470af604ac32c88c504de0b32020c06d002a001c29c869b0cc219642bd812b07f60cb200ec0ef0039009e427809d11510076003866900da00540038607007a007424f88e1061e1de41a681d50182178c0858bc716622b745778fdd095d0076036804b002a00f400380c1052a181c00e830d1f9a178c08585a9178e1dbc6b88b3115ba0984577401d802a00f40038bc3052a181c29c818d020215ec33980410d3600740ea8047098e066401382d30bc613b45e380490b8216ec27d40499152269c1ea897e808314e401e8015000e15ec4f182b112de0764093812b013e0124020844301e504ae339827b04da2312093c53914a615ea04fc03d002a278c0ec82cd04de018c13c404b80da001c14a8015007a14e40d48147037a0754330865913c6168404f8b31208e1dd43c980c7009603cc1fc8185065903ce59887ef037e3dfa063cb35114216da04fc9ad0446256204ec9930696262a025c04b038a1dac169404b83e6012c11b406d800e19a4077800700da06f40608015007a027479980e716322bfc4758aef156a086c39f83dd16190276003806d061a1a6c0f081e7037a03040798295002a00f47e685e3018e135c04f81a3061a181c26885bf0139027e00381bd01820c3434d81d5007a00540e0853917861fbc04f8f7f0fce2bac5d48be516ca2f42063c00700da0c3434d82951f9a178c0798015007a127c2fd8bc30fde031c3228140818f07541868f7f018e167c56e8cdf044d031e2fd812f0d2a18ca036c0f30ade0054003806d1e6600f409380c703aa063409540c783aa3ccc14a853901ce051c331818711ae031a093c015000e01b4799803d079607fc0c6818080db00540038295007a14e409f862700da127c470877903aa03a401382cf06262f0c0e081010d023dfc42d863317ca1f24168406d802a00f403681d5031a049a095c1ff178604aa0c3c18d17863634095cf7f13c61684319852717c101b600a803d031a04fc00382950d361c4c329806d025607fc0c0c96f13c6076445e406d800e1c4c0608015007a2f0c0c6818103fe25bc4f185a103b218cc2ea852700d9060600a803d000e2f0c34d8653031a04fc14a853907e61494080896f13c607646c68632827f0054003803d0a7204fc24f88e10ef206040ea80c10c4a278c2d081c117861a0404f413f802a00f42fd818d13c616845e1813e828318fc0978722827f21d4097cb1916722bfc1fb8d8d08c61ab2095c0db0a65049e6c688bc82172ce459a896f04922caa079c0c501df161c00340c7804e3392062c0150215027e2fd863304a61754293874317121e84211406d8b0a37c45c44007807a00545148015007a03bc03680c720222cd42cc8c530c6e027c0798aef024e0b5c260833b018a073415382a916561514003877b13f60fc4200824e824f0c4426581b100fa18c40c380d102ad03ce8088b3503623e04795897305ae27ec0a08b0d0dbe13841f7409f802a00f407780c720222cd42cc84930c6e14e40f889f31c92278c14588a11cfa027c577829301e6107c0c5409f9f020116022813e80db031c077803d002a23ac4158c530c6e049c57784c3018a0b5c264809f166a3f1c0cf806d0b261b7a036c4c3019217ec12682b7066e10c4036409f8986032431b8015007a166465b809e824f049c01e801511d620ac629863701de17ec0958b35046e0a6419b82d70b3e13142b78f1f1e3a076c4d3412b81de131c0638493007a0054475882b0c6e17ec2cc812b05ae1314097809f1f423c82097c015007a32da095c4c709260d4c34c8f3d07ea01cc58689fb07fe0e7425c853c824f00f400a80ef018e04ac24989e30b4223ac4158c530c6e04bc2d08c530c6e131c14c8189024d01b60b4806d0885062626282d6825700f400a89e31c9223ac629863701de031c2fd88a1048e0b5c2648493002a00f44f185a111d620ac095812f95de032426180f28257168400a803d04be049a077c015007a28a400a9003007a31a436f896f03b6319c7bf40d982c639c2063c0151ff903162cf812a817b0e7421f40158c422fac00a40a18c6e080a00ac0a103860052050c015017a02840de830d0d36011c0f08ef3093e30346c040bd802a070c05e80151932038405b8ad2817b0d6c00a80c50cde031c05e81c2818f005425980c712c5031600a84bb018a03645768af1049215c457440d9860e0052062c015018a12fc25984bd01b206540708571016e2d341a782491691036625f84b3114a038405b883a818b15c406240c7943a0b9443440c5a036031400a84bb0c8a028431080ef1e52195432c80c7096214e406c82d302131b6c0e2895703e903be00a84bb0c8a122c063cae9018e257a00ac015017718841a640158af215c400a8b1b1626) (ReplayFast.packedGroup 6 0x170c0424055840e2c8a023c10b0027011c03d8627007a01542d686030026120c3a9807f008205847db81eb013d01fe24185ad0622152c1bf903b0db63202023c0470ad60152023c07b00aa004c2bb8f110aea400c07880d101c202e406184bb00fe011c18980550aee01ec0098f11017203840789003007a3d4c1b78c5280ff01fc13682cc80ff015401e80dd002603dc2bb900300f63c4405c84bb0aea030c38380e101a203c407780471ea60f645ff84ab0dbe0e74110807f0cd503be1398bff01dd037602a8577200601ec0098f11017212ec2ba80c301c2037207bc0550aee400c03d80131e2202e425d85750186038406880f1007a0e3c023c2d707d6011c629409784d609a203dcffd0aee0156009803d000e01541038b111fc62c8c4fb84850ae23e3c32a8b1d02be2c94309809700f62b5444e831307d61e4202ac00700aa081c2b88b2280ab004c01e8007040e2c447f18af7163a2c8c7c78b251ea213743e487cd0f9e1d04344842f17f62b547c08ae70976116c533821a8027004c2ba805481e3404c57f4055802615ac02a40b9a01e2bba042cfa71619015605c803d002616b402a86271f6e120c3a985f5053a40ec0c8838907ae04ea02ac0130aee0154070808481df400c06182d707d609ec1fe8eea81c3400c272905d15fd0216009857700aa314c04280d101861b7c2c88771010a1c1c8018aff1056067206ec57701a20d5416b859b07d6314c3da804715fd015605c80130aee030c801803d091a221416b859b07d6314c02a8bb91e4d03463cb8b2a81871df459a40b99ffa15dc009409f81ba13e2048c0910269021617381fe80db136411d40418b5a14c40f18160806317c438f8ef28027001c009820719ad004e0038013040e3f8c59189f70cae190c0184013800e081c03680070e9a15c457b8b110d7a17840208013010a027a020c621000e3f8c24b8f290cb2195c32a803d02123ea405c800709d61d345888155008217fc52588bf00a2284c0a28c708083001c2f0857115ee1af415a842d0082040205cc0070109027e15987c9163a3d445924085a01a2c82022c30118d2285201ec007008a021401e809f040d00f601e8007008a15d4103403d808a404c3078007040e021401e8493017232940618f110362403c37484c10802252c06081388187011405c8085007a33dc3be859d0c52314c667901301861ba43f886ee8187333c0038207009a124c2fc84c70e320d647ef81df1f4e1db420d8c928173021401e8493008a001c103862907ea1a84061888b0dd2134c6328c5280eb131c244873d1de60d440a540718cee1cfa022c07100ea00f402280b1178627cc7fe89e3202211fc0f781b11e56228459a813d161a04e43838aef0b3a00ec20184b50182034437082b507e2109419b81611482069a022c07100ea00f40428c47202227cc4f188a1166a167405c804505ae1c1c57784c10ad6311c629863720222cd407084d31482092a070c63705661f2436640b9807a021462389e300e201d48088b350b3a2bfc4f980b90e0e2bbc20083f504963d14269839d161a12d421f40b9899603841af9038810b042c01e407180ea15ac03a857500ea180c01e810b025e189c3a980ef08fe311c4758c5313c60a2c4508b3501e20b5c093808500e204f409c8c1f007602e407b412f807a01d40858c47025e15d4629863711d6278c667828b11422cd42ce813f07d21a8416b808500e2131460d85b8827f278c59a859d11420a2c6298bb911d6333c35082d700e21314290808509a6306c2b3412f80ea00f40858c470aea314c14588a1166a1a84093c9e30b3a067c31b88eb199e021416b8071098a306c15a8247077205a41558a2882173ef47fe40c9940e24941238b6880eb00f40038fe3188e2c8a01ec00700ea081c2ba8075007a3ff40038207013e400c3be810b201e12ec064410b80ea00f48018ffd000e081c04f901308c2183c31687ab0bf2030c78882d7199e1b0c7d340c999ee1df42ce90032026118462990630ddd027e24180f103de013203ac03d000e2c8c2ba803d013e3ff40038b2302161c1c4f180f105ae168c0649003166a0fac03a410b8c4e03ba078c3550b56189c241875303de058204fc03d000e2c8c0648575013d03268018ffd1b1a12ec7888aee813f00f44f18b3513e6400c078870715de027c16b8a2907d616744fd845b04b6314a04fcaef0e0e278c59a859d200603245148007164616ac4f989fb161a116c26a809e81932bbc4f18b350b3a400c51488eb13e627ec064840108b62f0c6f840f1807a278c59a859d051622840038b2313e6400c7fe8f11018623ac16b808500e20fac60d8c1d0b7101765e182891dee0172061c48d06b2030c05b8fdf01e103ce5f28acb01e62f8a03bc077160904065d08923159207dc5df40f38a562722077c83508f207ba062cf7300ad027e201863b17b219b421f83371e0502765eb8637009501d62d988a113e62f0c2dc406d800e2c8a024ca450b6a17442e58f46807b001c024803d0aee3e3a024c0070aee2c4201ec577007a001c03a8827009207c42d9828b013a001c24b806c813b001c4b34075807a001c7d8848f000e01240f885b30516259c036c98714422c944ed85ff03ae18dc1408571056616e473e8d411639012e2ce88d51ebd011e26e8046809316cc4fe40478a02)))) (q (q (q (ReplayFast.packedGroup 6 0x100430984bb09ba116c674823d1f821f243e587cf0e821544217821b088a140c01a805706d60d0202ac31f0009013e11a8594808f011c429404d95da0a044e94047850221ca022c55d1be9010608a8110807b06841a1403384aa0a2a018c3cd0a4500b63538afc804f19c433e40198bf617f44c44015928603ec4b040138cb23ca2007c4cf1a05001e00386690025001e0098007052a339410480078026001c799800f0aea0062007c00f0026001c79982951f9a188424f8fdd1e660a543bc8fcd0c12127c31687a90e823f2406088f10505003e00980071e6600642ba8013000e3ccc14a8fcd0c42127c7ee8013000e3ccc47082950ef2035c7e6862100322b6401981e5061e127c2a48bfd13c62cd42ce88a1051617942f3800f099613b42d880c71d861e4c1cc8515070e1e1c69d8e55066a04a41ce889518022262007c4990a1613ac7604007800e15d40038013002a00f401981d5001e01140138cb918f217e4060802d128a18dc115822d0f460a8c22e89d503a62372016ccb9008218b43d4874105c5009e0188013008a31e40038033002a003c66a803d056207b40f280e70cba081422f8fc9064619d426280270b1e23c4016402781ce0c8c7e482951f9a13b42148026808b001c2ba8013000e00cc018800f002a335401e81ed03ca01144b7803303aa2f0c4508046808b2284145874f031a0304073865d13c606e45aa844d00ba13ac2858cc4808332e4545873b0dde2bc2016c92f0451009e27581b90c6e117c26286f301f21d740ae85a30059003e01e8013002a001c0608031006601340138c7900821a84007862d0f521d04022404198f20d542d582b103da030401982951f9a02d42ba8fc900823d0c48f404188be126426b81b90cea18b427687a909621d0427582e30fea0104100815c804f0134003803d002600c401980270d4215d414588a10b6213ac2858ec4804f0d540198bc30b5603042ba828b031a278c4508b350b3a009c577804f1e8a247c1fa833104020e6c22c832f0bdd013e2fe859d0932135c0ff81b9013a0f8c3b28e52809b001c2d5803d0026005415881ed03ca00c414a865d099a3f342ba867509d901163798b09197e18341718aeb0b2e274a020c1b90d2632fc4328f4110cd005601e80130062001c01982950c0e1a6c0c182ff0cc2196432986630082011400a81bf009a038c06985750dc20a2c450874f02c2174c269827d0bee18242d88cc90ace03ca026c69b0cc61964330875502c206cc38a4045807a004c00380330082021c018818317861a6c33082ff16aa00544f1896f008a038c06986e102c215d42e7838b051622843a786c5064a0a1c55a8273013233fc598821d04810116060875509ae2bbc56e81610b461d1a00ac69b0cc20d6400a40418026001c34d86610eaa1bea01ec0130062001c019829503521bcc0ea81e503da00f40208075008a15d402685f901fa32e402789e90d6625143d18637054611744ea88dd03a62b3a027c0fd123a1fdc11586d4809b0754026404795de17f40648add11d6074c4f1404580661a82020c03d00260a5400381a903da07940188045009e15d414a81470cc206a401980611f9201041aa8054808318dc7ee82050de60104023859b0b460bac42b406183aa152c02680559f32247a027cef30655011601e8013000e00c4022857508b20a540d481d500661bcc2a583951f32129c023804d1f9232e417586ef106e21ca026c9e31786228456e8aef0bfa091c47540478de624743fb8041004d011601e8013052a001c0d481ed03ca1972020c45f0eba1314102403d807a06d4048403d80260a5400381a903da00c4019803d069a182426b84990aea0a2c02282cd0626018c255804f00810116379800d009e2c2422a8cbf0daa21d2020d05510a2210c4238537108900f614a81a903da07941ac857e80670c340f4869a806315dc003c013000e00c4019803d037a03045918257164a01dc573403d800e00c443e80330bc22c8c07e825711c62b9c26188b30da900ce01980130062006414a80e7028e06f43308659007a04ac7e88b7507f60b2201ec0070bc2246459188e316222bdc25f88b3029100ce2bd80318176004a00cc00701760da45914013800e00f40098047188e015430184930032071c0d890111e22314c16b80c30172166c260856b01a200cc3098031027a010403085ec8067004c0238c47000e015400c8f11017203c401e8c530c2a071c16b84c12022030c2cd87070362034403c80450dd21ed416e8c648063311c78887070362071c2a58079009a011200cc0470026124c01e8007188e01542d6856b006200643aa807b02c207ac019407b8b5a0d741aa80848063004c0238c4700f60b5c07880d10c3200f4003805518a6027c06180970b3600c438380b9098201fc35b807983ba01e42b3407f8026011c623803d000e015401882d7013e030c068819f01721304383859b0c6e1adc03f81dd03260adc1df88eb20d6330a018c0410062096204fc013008e311c003857500a9025e0098047188e03c4068807b05ae314c19b800700aa0d6403f80c2810b1b042a58097176901fe2cd80b90982100438386370d6e064c129874320d6109203dc013008e311c0788013008e311c0038055092600f444280b908023d141ce8c5300f61384042407b98a6034441287c90eae) (ReplayFast.packedGroup 6 0x35c041815701120004046808b00ce01940568d6d19fa35641d48119002235a200bc4cb0922015401c8059002e1edc0b2805d086a0b540569019075e0eac12c80f480bb124402e80a7100a130405f405d892201ac0328801075e002c6c5841d00ba207405fc4b710410176330849100b9005e01c8055099619c400b81b10a1a035405f85d30b0102fe01c805900aa005c0d88805098202fa06ac43505aa0eb40564017980e3f0c60386610d76020c00b8156807301542488ff10212041401c8173072e042a01cc49109e6056406a817f0072020c00d83ab0116019c0358e3d1b4638740148d16821704dc3d687d681ab019c032806901a904167f886710c02019c0328069020904267f884cb0ce21804033806500d21edc082c17b02de03566b382771add01561fa816500aa1f5a05fc0550fb1028e1fa86b480ab001c08380a280470154011807880ab015423a840b0c3e1f7202ac023191e195c5f680788047008c6478657035a102c252807a8047008c1a4840b1e0201540738bb680ab11d420587dd0c3e01ea011c0550692102c78084750c0a02fc0e4802301ca041409d40bf9e56042406a8153017d042630f834908163c0401181e100f5015634c80070ca2323c1d78054820b0e041c882f48207149c32540fd886e01bc26e80fc82030e1439b401f868e007c268826704020f1204ec3db054e18dc04e80c281ff12c40a581c2803b17ec00e40fd89aa2452067c41f019e11c418e86b081a721cc16f8a7a8143028410982171a210286687821f1bc102162fd87c2806b00d42cd83eb09ba18547934035810a00d406985710141034e58e85fb0b32034c58340a19cee00d426e80fd0f923c2c07f85fb0b32034c05040ff800e2a8207ec3051cee12fc31b875701fa07dc5de4085806a0c1425f8f51058a1f243ab8682806b15dc07f856b0a7239dc21b84f316563d443e487cd0f9e1c2c3a087570d1210bc0fb882f006a22343f489990136221404289f881ff040c07f8101060a12fc31b80071fd606ec3e480fd0ae22d62081c577020339dc08080ff1e7d040673b85b316be112c2fd80d3169503fe7a887c90f961d5c3d581f701fe2d2c25f8305058a15dc56a4035860a12fc26e845b080200d4211815b0a0503fe30a84610c5903f62fd869081f73a0432b8bec81ef12dc20384e1185a20943e487750eae0ed459f40f3800e3fca017c007005d03c600383ec81df001c19940e1800e2d9a06ec0071e5903663be8a6081a718ec21340d189821c82063c495074e1eda05cc965000e1eec53940af850225c204bc48f012d028e16d8ff305be282a050c0071535026e245848d00f101260fe85b500921e542e4861a812b14bc0b0405f800e017a038c00714f9018e061870905f100ee2fd8f1f056a1a140ea83f117a5000e001831f001a12a44a14003863e003401d80030956026c03180c7095229fc0388a9d012a039c0718a511192028c1358a7b051606d40528ddd005e1664050833b14fa009c53540a5861a0cfc2d681e91769028e2bc802f14f9025601d8003001a12ac03180c7036601c606f830f02f201e4038828b036e3fc433882551a9901c62e0875080c7003418f803b0136067c0318d2d025204f40154063857e1a4c09e885e8077030414f831f001a19e401d84a90ffa29fc3ff80a500c6041c06f80e7119229b40388e971cb63804107818f1d062eac1c483971b0a3b2c7688095015d01c6052867900e209c47364071801a00ec052806301be01c405c809501460e5c74e8d91041e2eac74240b9863e00342548a6314fe0c5c01d806301ce29b406f88c9020e1ffc3fe80c1053e02bc1cb82711dd502be1ef84a11ef2034c3828f9105da0e4c34386971c0d01c605780a300e20e2470540af87120e5c7714071863e00342548a6314fe0c5c01d806301ce29b406f88c9020e1ffc3fe80c1053e034c038831f001a12a44648a7f053e02bc01782ec815f1c1428f8f730da2040c05c81ae80e3041c1f08c6505da29f438285711ee629dc18d810300e202ba052c31f001a12a43ff8a7f0ffa298c33c80c1053e0e5c068831701b23a3474e8e4b1bda0294089885f01be039c4648a6d01a60f7c1c48e9a81b31ffc3fe80c1053e084c1078e531bee3af473e811301460abc42f824501ce232453680d307be0e2475c40d382261bdc25086870e0a0bb2068ce9704263ad2063ce4b042e346a04dce97042e34f2006c00d063e112413d8ed6801b09b404d831f01a6034410c80d901360c7c00680c71a7903660638e8281a30c7c06840d381360c7c10f80d19d6a031e0178d5a813709b4063809b01a2086413d8ec281a3003413d8e868193158c59b409b9a72086404d8d24818f087c10e826d1cfa026e2b88c84802311047c180110d1d00a6014809b1f5e0412008cf6b1ee60db400880fe80e70f4c0398f92818717ec2cc828880c30184439407580ea21ba05dc0070a7500f601e819a816b10f405a40b989ba324467440b587ce1cac163846e813f03640b188c2813b185c77b83210f7a0afc2aa409781ce004c2ef40879d12085c69a40858b3a3d7a03fc007063d004e2fa85e70026051a03dc007194d01e600387f280ef0e64089812d1c0101d647281a51625018647481a5162d01762678fb3032e029a027c04f046a2e8202bc5990f8d012e185804a806b)) (q (ReplayFast.packedGroup 6 0xe4c1cb80010afa008403580588003007c112804305c223ac57784c3164617ec00b8b351672092430b8599102e03c4220843d00020afc4638666800300046f58de31bca37341ef8262800b010c00b801f0052001c2b8849700ce04f42548389044a00145108b21163a2c9401881fd0c6e021457384c30096276c035807d15ee11046ee8de2800b007c24b813d0712089425480430ae2019c04880c1002e00a401d8a27166e2ca401886370a4e2bb4261808315fa01f4035800513c1020e21d845b01a22c5c5f48ada8077007c24b813d0712089425485710122030401d80e1165a00c40fe852715e2018c035807d160210ec22d80d116362fa456f4063802e007c14589e5050237841608e888077007c24b813d0712089425480430ae2019c0148249144600c457484c30076018c4ee823300c9018e1248029144600c45748497061a01ac03e8af908b62c4c0638be90cbe0994110806280fb187c20884528077019c124801f15d2130c0148a230c2e18dc2cc85fb002e0b8416f800704fe0a2c18684ff205a018c557815105e600ec2dc866709ee02d2021c017005201f42bb857100e2024406f8a27008628aa038c017003e0b7c00380d300e221da03ec07900f6037c0484069803e028416182c100d101c6436824910dd01ae035830d0eb2078436b406b861a079c3df40699a52087c7444063803e18dc1248ae9155e130c182806280cf005c47488ed11c609244724065802e2c9c58f8b2f04922cca02ec9d90d1a278202cc04b2092273a01fc07901ce0df400f82e1007e2c6202ac017003e0b840148a29144e28ac2bb8571008728841248a228073005c145801f05c2001c6ad88a1010d005e01c801f05c215e403c804300aa005c577405581ce0df200bc01f05c215e40218079002e176455a80071ab6404447582390021005e00f82e10af201e402190110fde2ad401c80071ab623ac3398493167218dc2ba8b2310662bbc00880b3028a08e431a84d3093a336400b8adc808715d400f82e10af22c8c2fd80391672185c31b8079000e2c6401f8aef00860c3c06f8f89048a07440ea828d1ab615bc595888303fa149c6d6805515fe120c74b841f083221e202ac40109ba10e2021c579003e0b844758ab50af2007c1708b1916720ba4008403f803e0b8459c890d156a004417488ea8073007c17080290af228a200fc01f005e01c2018c48f012e039c2f385e910fd00a606e82d9003f001c53f857114ee001c2bc857714f6092453a401b89b2138454a4011800e29c458782e1161a15e42b88b0b160e09242bb8b0480170d6400880ed01b6002c370840d1e1a0584330875880230d6400881ed03ca026c6114011877a0d92005c3590013129403c40058616040a000c001000e1ffc17087e4800300040048814800320640008577101d0006005881b000a10cc00087ed0c6e0c2c00884b9101500163f2800b00021fb4185806500d2167414082428003206c000880d00ce01ac002878d085a202c36482bb103219c440381ad1011001640c806b00d2006c40985890b1a001439a401b9026206403580690b1a007a000c0010fbe006c1828802803f15a4408401b9036006c033806b0ff2202c142875f093a047200dc4bf00ce01ac032830d1036202c142875f0862059c0608f310ffe0ba440140178bf61ca2008c5fb0dd9002e00087de801315e440c40019032002c003800100ce01ac3f68803103620343ff83030c6a1c3c2168285101500162b68810800301ac00280650002363c000800500ca01ac03482771afd001600080051eb23762002c2771eb2000403380651add0006000821100fa001433786a5103615cc40280090b3e203a004c80f0386019c0358065001220a457286c906761ce2004c80b00ce01ac03282850eb60e841e1833b100d0006000866f000b01f40358065101a001439988150dca2012002c80b0e96019c0358285103500060b6817102ea01f4188860102b20014332825d0002122c0e1814300b1000612880010012070c6a6805880130ebc0a7400180d601a46d98e4d1d560484000805909fa207c25b8828800301ac0348db301120024000808b053e032a005c15901120024045806700d601a427986710996002c18880051fe2005c12880111c5a05c40b68db31c9a12447558523024200a40d58d330da20e3427183271d49005e3008671000a340400b83ad0b49005e008806b00ca09dc6c74011800a18043388d01075900160358065042200147ac8c24800b01f40088275075a0012008c21100d601a4008400b80d601a400582111f8a00467ac8cb08017004400b830f18e6132c3388491003e006c52783af001619ec0b6852280172164035806500d2002c01f80311afe3414139826b024a35ec6c182150fa500c60358065075e362a00dc017003e1244008829f09e60564032801b00160eb403580651b0e362c6b1810f019d006e0418043003623ea00fc4910ae2004400b830f18e619c40ac80890012019c03583f501460594018801f02da0f241008e3d1a2e368c0668e38803f0f4c792801f076100c62d385b100d601941e383cf1b1d004600b8c730ce200e424880110062028c1e3816b015900e601c80168063132c0bb80308073037c338857109223d2400883f501460e6c0b582d5020202b41b983b08023124406f8f4901d2) (ReplayFast.packedGroup 6 0x324c21888ab08fa256a00fc007063e001c0178013003e008c013c0250219008e2488003022e19e408d4013805e19c42488d4d061a3cbc18f8579005a0a2c79485e9035200041878f4312522e141398943041a0ae411f8d7900be3582007c00f068a263a007c4d509c2267a005c577005d00260058575006600ec00784751586008c025803b08ea003c56180350176014429380130046011401b80270c6e1a1401d840b001100de23a800f158600ec05d80510a4e004c0118045081600dc004c337001100de01a867f0c6e00e2005c03b00162ddc2bd803388ea102c55f400b8816002c23a8abe801f00ec03d400b807615ec01d805100a6030423a80230026001c205800b06b2003c68180ff009e197c01480370bfe015401981d50aa6025429880e500f100ce1568001051e00ca01bc04f008e010406c8037009200fa02ac63b0076008c00980470395014e23a803b08161c6c38e837f1aae15ea01dc4770c3e30bc1bf80fa804f009c01d4041943e010406c400d800e0032021c0010085002e2bb800a809b17ec02b404187d6010201ac04d0026004426180ee805f000401a4027805e009a028c02f1655013e017809e809b00bc449404b805e0632023c02f0e9d0116017811e808700bc1774041805e28ca01fc02f141900ee0178a08807300bc59c4037805e24fa01ac02f12dd00ce017894e80572be44c889750596260a00dc00112c1005e0008964802700cc2b8801b006615e424580350eee001c34c80310ece03ac2bb80c1005203e401b801309b2005c027836309aa1d8c2fd859900a62aea009c31f0372004c015808f062a06942318e6a802706e43c48e5d07d21b2c3b18061002601d201bc31f03722aac2ab80371cba1b2c3b1806120aa2d0c03a40378052220400b8041028a01dc70d403580661d9c00d80eb0062122c266869909d619c41fa80aa8037006c0198c0d0bce2faa00dc03300360d4c61c8020803700cc60683ff0af21d9c2bb80070d3215c401a80290c7603e435b803700a2013c1b1855f0bfe030c293805715ea076c00d8950806f0c7c275800108921e9471b4035852e22ec16c814c806701e405b80e700f500b60008448805300044b14027936207645ef4021800203ca00fc0011081005e07e806f00da242a009c4d918590046000895e800b2cdc05789e48003007c17080171672185c003800104e6015418f827b000a07546ad8b3900262cc40f48f9d1645001600f82e10022005c03c800104f6001c02a8273063e00140a18f8901c6024c00940178002001c02a80110ae2220a008c007000209cc02a831f0c0e007c1708653061a00442fa85e9002e073a008c055061a000400380110416007c1708273063e005e13d85710027356c55a89e30c822cc2008c055061a001c0008273000a007c0e281a900220b046e8823100aa0c341878f42802300040e28055061a0c3c003831f000a004c0088f430c9d004602a800700020c7c0e28013061a0044187865903f2005c00f82e113c627944f089c7115a27dc4ea803513b23efc2b090410632277a009c005000209cc74f82191ce90046003800104e60c7c0028017003e0b7c0158853008e39e474f821d14d2080469a400584da000603f801f05c200a40008a290ae2007c01480011456005c51382e11452288c12485771441000601c80210002007c01f84a90072001c018813b0726001415f82c114a2366c20f8de4800b007c000803f027600441c482250072004c22785e908a615c40028393006212a40138de31b5a3a44220841f15c1009e00f81fd05862cb45748b13088e2be2008c005000200fc09d8393007200c400f84a9002e0a2c02e8011004e084c1618df4804f0a2c7448dad1d22107c0264011802e007c15f82c101920a046f04005800200e400b801f000e3efc2f4861d0aee113c00282bf1bba40b4064824900c5001600b800100723efc2f4844f0516007c01f813b071208940588393006212a40028717008a2b82002c017042600b42208de2800300fc01c8001003e26dc00b80070cf200dc034828b061a1aac00280df007606d47df8671004e18746a6808100ca00cc2898b6d0d7e141c008805b17de0e7c2518adf1fd60542002c0010cf201a400b828b003e00dc01c81b7036619c426587d1000900fe01c8001007e04cc24881b6807f005c000839900d20a2c186801f006e00e40a180330a22125c0db4039803e0b840038079167200fc577803908b20e642498483163203c46ad836e8073007c1708017166a00e45918599007e2bbc2fe8b390c2e01e400380430276037c6ad88eb0fde130c2564043803e12a400b803905c22c8c01f8aef1672185c00080070cf20e4c6ad8043061a050c0ea8f9d166100e600f82e1002e00fc57780790002001c01c84a9007619e41c98c291ab6010e14588a10e2d00ee00b806902760a2c13580df01c6029201cc079000204cc1cc8727007100060008079004315dc002c57100e100060218017003e0b8404880010aee15ac03d8b35167223ac5958a0501ce18dc0fe828b13c622845778c950986012a000c0910182007c170800500f6039c5778021027a12a41c480008043007c1708b39000e124c2418b1901e2356c3c040018086007c170800511d6024403d80e715de130c07180170af62c8c2fd8b390c6e2cd42cc8459027a))) (q (q (ReplayFast.packedGroup 5 0x44b3401f861224d200cc0c7005d005e209802e802b3efc0174013892e00ba008c671005d00362bc802e800b02c40174003800e00bc000800d000621040028009038615dc00880df002625c400480010032254c4a19049113d004e017800d0aee00040018841090a104c2154011805e00340008003108215c42bb8485082625b44fb86590026050c0ea897112d20bc44b34003805e0c7c00680090002004c00281070022005c234800320a206e42408e5a800700bc0068481061e00140838017001a00240088469063e004c00180270285003618f800c801f15c4017400d805e000400a8841001e003400980050ae209ec4418e5f061e06d2006c02f000a00c40008013033e009401784970019003e0178001002a2104009800f006600bc00f819f00020054420803100260014012401f805e004c00a8001108200c40078023003e260c0168033892e3802016c0131b3a116420f813b072637ea00fc02f0026005400088410062003c00f802b088e0042015c00112e1008e00780131b9e000400a8841000a037c0da401f800200144b2400f801e00bc0008015108200c40098005053e067c00f8023004b116409c80c1004a2592011c023005d00964b880110f02006a00fc001129225344a88043128e1c140628780801f00bc0028001002a210401881c30026007c00740238002005442084970951007e017801f000200544208031002600140118123000a06d2011c949129a116c4a3401f805e000400a88410026001406f8f89048a07542f4801f08b23ca409d85770ae219bc1c4896d12ce13bc01e8af905e2265200fc02f000a000400a88410062070c009800f801e007c4a6400f800a004c00082c3005213ac0078e98803f25243c78950802b000400a81070026001400f80771b9e19e40128a430371007e00980050002045c31c87c11c06003c0144013800e00b2002c007005a00a4017801f00460e5c1c983890aee15e47df85e9048a18742f285e30bce1254018801303aa02c431d8001003200d4019887b000a113c098851b09a618bc035802b066a101c05e400590f600d400c863b125e00ac1438c93125202644558981000a1562019c02f0ce219f426480730dd60ec2011c02f003e15dc2bc8fbf0bd2091430e86090bc6125401880130ce200044b68023006e00e40148035006500e6317802e806f163c24d8890806b12d425c88a2806700bc31d896d0032075433880330a32134c33389a5009a26a2019c63b12da00641f48a44804700bc000801f0af215dc7df84950162132443d813d005e17a43318147018200a431d84c9096200c400c82450c3a067c317802b056e) (ReplayFast.packedGroup 2 0xa4264802501ee24da004c003002200044b680050016008c2cc801d0152000c0008021003206c400f80150bce00ac31b83e907ea0bec0048a44802f00044b440098006008400084b10ed206c400c4005800e005c002802b0006003c005800112da00240e180010046009e49a80258002250c04e89688047)) (q (ReplayFast.packedGroup 1 0x82000c007001a000c0078001005625b40058023000a02e400484b3005100260008026800b000c0078017000225b401580050036002c01180090962) (ReplayFast.packedGroup 0 0x80030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26942 : (runProg 6 (evenMask 217) (s26942,get4 s26942 0) p26942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h64 h75 h84 h87 h93 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s26942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4369 u32 32) u93 93) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),Z5301,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7261 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4868 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1195,Z5454,Z1195,Z1195⟩,⟨(R u100 Z2276 100),Z6332,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3325,Z7533,Z3325,Z3325⟩⟩,⟨⟨Z517,Z5018,Z517,Z517⟩,⟨(R u62 Z1507 62),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2475 u64 64),Z6719,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3568⟩,⟨⟨Z699,(R (R Z5147 u84 84) u127 127),Z699,Z699⟩,⟨(R u100 Z1848 100),Z5771,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2729,Z6983,Z2729,Z2729⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4559 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5346 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2157,Z6068,Z2157,Z2157⟩,⟨(R u121 Z3048 121),(R Z7306 u55 55),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4910 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1289 28),Z5497,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2308,Z6432,Z2308,Z2308⟩,⟨Z3384,Z7637,Z3384,Z3384⟩⟩,⟨⟨Z559,(R Z5041 u127 127),Z559,Z559⟩,⟨Z1659,(R (R Z5640 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2505,Z6795,Z2505,Z2505⟩,Z3633⟩,⟨⟨Z759,(R (R Z5179 u84 84) u117 117),Z759,Z759⟩,⟨Z1885,(R Z5806 u127 127),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R (R Z7052 u55 55) u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1098,(R Z5382 u109 109),Z1098,Z1098⟩,⟨Z2198,(R Z6172 u75 75),Z2198,Z2198⟩,⟨(R u62 Z3183 62),(R Z7394 u55 55),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z440,Z4949,Z440,Z440⟩,⟨(R u28 Z1347 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2365 62),Z6513,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,Z7727,Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z5088 u84 84) u93 93),Z599,Z599⟩,⟨(R Z1735 u36 36),Z5715,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2584 u52 52),Z6886,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3708⟩,⟨⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,(R (R Z5831 u109 109) u127 127),Z1948,Z1948⟩,⟨(R u116 Z2917 116),(R Z7166 u55 55),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R (R Z4813 u32 32) u93 93) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1124,Z5415,Z1124,Z1124⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z7464,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z479,(R (R Z4984 u32 32) u96 96),Z479,Z479⟩,⟨(R u28 Z1403 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2413,(R Z6628 u55 55),Z2413,Z2413⟩,⟨Z3519,(R Z7822 u55 55),Z3519,Z3519⟩⟩,⟨⟨Z661,(R (R (R Z5118 u32 32) u84 84) u96 96),Z661,Z661⟩,⟨Z1756,(R Z5743 u117 117),Z1756,Z1756⟩,⟨(R u116 Z2648 116),(R Z6908 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3752⟩,⟨⟨Z895,(R (R Z5244 u32 32) u96 96),Z895,Z895⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7216 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4435 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z961 87),(R Z5312 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2102 57),Z6020,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,(R (R Z7271 u55 55) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R Z4875 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5461,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2281,Z6352,Z2281,Z2281⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨Z547,Z5022,Z547,Z547⟩,⟨(R u62 Z1519 62),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2485,Z6739,Z2485,Z2485⟩,Z3589⟩,⟨⟨Z703,(R Z5151 u84 84),Z703,Z703⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5781,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2743 u55 55),(R Z7021 u55 55),(R Z2743 u55 55),(R Z2743 u55 55)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4623 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u23 23),(R (R Z5350 u32 32) u96 96),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨Z3071,Z7326,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4919 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1300 28),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2318,Z6452,Z2318,Z2318⟩,⟨Z3390,(R Z7672 u55 55),Z3390,Z3390⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1672 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6809,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R Z779 u32 32),(R (R Z5186 u84 84) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5812 u117 117),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2813 126),Z7089,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4763 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5390 u109 109),Z1103,Z1103⟩,⟨Z2220,(R Z6188 u75 75),Z2220,Z2220⟩,⟨(R u62 Z3193 62),Z7417,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z459,Z4956,Z459,Z459⟩,⟨Z1358,(R (R Z5576 u93 93) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z6529 u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7777,Z3456,Z3456⟩⟩,⟨⟨Z620,(R Z5093 u84 84),Z620,Z620⟩,⟨(R u100 Z1740 100),(R Z5729 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2599 116),Z6892,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),(R Z5224 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,(R (R Z5837 u109 109) u127 127),Z1960,Z1960⟩,⟨(R u57 Z2935 57),(R Z7184 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z5427 u93 93) u117 117),Z1128,Z1128⟩,⟨Z2255,Z6268,Z2255,Z2255⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7482 u55 55),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4988 u32 32) u96 96),Z483,Z483⟩,⟨(R u28 Z1410 28),(R (R Z5612 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z6652 u55 55),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3527,(R Z7836 u55 55),Z3527,Z3527⟩⟩,⟨⟨Z678,(R (R (R Z5122 u32 32) u84 84) u96 96),Z678,Z678⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z6925,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3758⟩,⟨⟨Z908,(R Z5264 u117 117),Z908,Z908⟩,⟨Z2030,Z5926,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z7221 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4451 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R (R Z5332 u93 93) u109 109),Z973,Z973⟩,⟨(R u121 Z2123 121),Z6041,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z7284 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4887,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u57 Z1242 57),Z5470,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2285 100),(R Z6400 u55 55),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3352,Z7597,Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z5032 u109 109) u117 117),Z551,Z551⟩,⟨(R u126 Z1546 126),(R (R Z5632 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2493,(R Z6753 u75 75),Z2493,Z2493⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R Z5159 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1859 100),(R Z5791 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2774 62),Z7027,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4679 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z5370,Z1077,Z1077⟩,⟨Z2186,Z6120,Z2186,Z2186⟩,⟨Z3103,(R Z7342 u55 55),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z404 1),Z4930,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1331,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1331,Z1331⟩,⟨Z2348,Z6472,Z2348,Z2348⟩,⟨Z3420,Z7697,Z3420,Z3420⟩⟩,⟨⟨Z583,(R Z5067 u84 84),Z583,Z583⟩,⟨(R u65 Z1698 65),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨Z797,(R (R Z5192 u84 84) u127 127),Z797,Z797⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5817 u109 109),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7103,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4767 u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5397,Z1112,Z1112⟩,⟨(R Z2238 u75 75),(R Z6208 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 Z3198 126),Z7437,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R (R (R Z4966 u32 32) u93 93) u96 96),Z467,Z467⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z7787,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5101 u84 84) u127 127),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1746,(R Z5734 u117 117),Z1746,Z1746⟩,⟨Z2629,Z6896,Z2629,Z2629⟩,Z3729⟩,⟨⟨(R u65 Z853 65),(R (R Z5236 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,(R Z5848 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2942 57),(R Z7197 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3886⟩⟩,⟨⟨⟨Z267,(R (R (R Z4834 u32 32) u96 96) u117 117),Z267,Z267⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2268 u36 36),Z6281,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3302 126),Z7492,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z488,Z5006,Z488,Z488⟩,⟨Z1449,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1449,Z1449⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6672 u55 55),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3534⟩,⟨⟨Z683,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z683,Z683⟩,⟨Z1791,Z5756,Z1791,Z1791⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6942,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3764⟩,⟨⟨(R Z912 u84 84),(R Z5273 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2054,Z5956,Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7227 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4463 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z981 28),(R (R Z5342 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2140,Z6056,Z2140,Z2140⟩,⟨(R u57 Z3032 57),(R (R Z7291 u55 55) u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4899 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5482 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2291,Z6414,Z2291,Z2291⟩,⟨Z3372,Z7602,Z3372,Z3372⟩⟩,⟨⟨Z555,Z5037,Z555,Z555⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5636 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2501,Z6784,Z2501,Z2501⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R (R Z5170 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5796,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u62 Z2783 62),(R Z7038 u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4738 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,Z5376,Z1081,Z1081⟩,⟨Z2190,Z6144,Z2190,Z2190⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7371,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4942,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5534 u93 93) u109 109),Z1339,Z1339⟩,⟨(R u62 Z2358 62),(R Z6492 u55 55),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z7714,Z3427,Z3427⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5080 u84 84) u109 109),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1720,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1720,Z1720⟩,⟨Z2560,Z6835,Z2560,Z2560⟩,Z3689⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5206,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1928,(R Z5821 u109 109),Z1928,Z1928⟩,⟨(R (R Z2904 u52 52) u64 64),Z7124,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3874⟩⟩,⟨⟨⟨Z162,(R (R Z4786 u32 32) u96 96),Z162,Z162⟩,⟨Z1118,Z5405,Z1118,Z1118⟩,⟨Z2242,(R Z6224 u75 75),Z2242,Z2242⟩,⟨(R u126 Z3203 126),Z7456,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z473,(R (R Z4980 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1396 28),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2404,(R Z6600 u55 55),Z2404,Z2404⟩,⟨Z3501,(R Z7795 u55 55),Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R Z5113 u84 84) u93 93),Z652,Z652⟩,⟨(R u100 Z1752 100),Z5738,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2642 116),(R Z6901 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3737⟩,⟨⟨Z877,(R (R Z5240 u32 32) u96 96),Z877,Z877⟩,⟨Z1975,(R Z5857 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2947 57),(R Z7202 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4011⟩⟩,⟨⟨⟨Z290,Z4859,Z290,Z290⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2272,Z6304,Z2272,Z2272⟩,⟨Z3318,Z7513,Z3318,Z3318⟩⟩,⟨⟨Z492,Z5010,Z492,Z492⟩,⟨Z1469,(R (R Z5620 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2461,(R Z6708 u55 55),Z2461,Z2461⟩,Z3550⟩,⟨⟨Z691,(R Z5141 u84 84),Z691,Z691⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5765 u109 109),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6962,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3780⟩,⟨⟨Z917,(R Z5290 u109 109),Z917,Z917⟩,⟨Z2070,Z5972,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7247 u55 55) u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u23 23),(R Z5307 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7262 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4869,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5456 u109 109),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u100 Z2277 100),Z6336,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3326,Z7535,Z3326,Z3326⟩⟩,⟨⟨Z518,Z5019,Z518,Z518⟩,⟨(R u62 Z1509 62),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2477 u64 64),Z6720,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3570⟩,⟨⟨Z700,(R Z5148 u84 84),Z700,Z700⟩,⟨(R u100 Z1849 100),Z5772,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2738,Z6986,Z2738,Z2738⟩,Z3789⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4575 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1032,(R (R Z5347 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2159,Z6076,Z2159,Z2159⟩,⟨(R u121 Z3058 121),Z7314,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4911 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1290 28),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,⟨Z3385,(R Z7659 u55 55),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z560 28),(R Z5046 u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1663 1),(R (R Z5641 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,Z6800,Z2506,Z2506⟩,Z3635⟩,⟨⟨Z769,(R Z5180 u84 84),Z769,Z769⟩,⟨Z1888,(R Z5807 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2792 62),Z7062,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4758 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,Z5383,Z1100,Z1100⟩,⟨Z2207,(R Z6176 u75 75),Z2207,Z2207⟩,⟨(R u62 Z3190 62),Z7405,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z452,Z4950,Z452,Z452⟩,⟨(R u28 Z1349 28),(R (R Z5563 u93 93) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2367 62),Z6516,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,(R Z7729 u55 55),Z3451,Z3451⟩⟩,⟨⟨Z606,(R (R (R Z5089 u32 32) u84 84) u96 96),Z606,Z606⟩,⟨(R Z1736 u36 36),(R Z5716 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2585,Z6888,Z2585,Z2585⟩,Z3710⟩,⟨⟨(R u1 Z828 1),(R Z5218 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1949,(R (R Z5833 u109 109) u117 117),Z1949,Z1949⟩,⟨(R u116 Z2921 116),(R Z7169 u55 55),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z4827 u32 32) u96 96),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1125,(R (R (R Z5418 u32 32) u93 93) u96 96),Z1125,Z1125⟩,⟨Z2249,Z6252,Z2249,Z2249⟩,⟨(R u126 Z3209 126),(R Z7467 u55 55),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z480,(R (R Z4985 u32 32) u96 96),Z480,Z480⟩,⟨(R u28 Z1404 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2415,Z6632,Z2415,Z2415⟩,⟨Z3521,Z7823,Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z663,Z663⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨(R u116 Z2649 116),(R Z6911 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3753⟩,⟨⟨Z897,(R (R Z5245 u32 32) u96 96),Z897,Z897⟩,⟨(R u7 Z1990 7),(R Z5868 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z7218 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5314 u32 32) u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),(R Z6028 u55 55),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),(R Z7274 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4876 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5465 u109 109),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u100 Z2282 100),Z6356,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z5028 u127 127),Z548,Z548⟩,⟨(R u62 Z1520 62),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2487,Z6744,Z2487,Z2487⟩,Z3591⟩,⟨⟨Z704,(R Z5155 u84 84),Z704,Z704⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5783 u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2744,Z7023,Z2744,Z2744⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4635 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1050 87),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2180,(R Z6100 u55 55),Z2180,Z2180⟩,⟨(R u28 Z3081 28),Z7328,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4920 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1302 28),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨Z3412,Z7674,Z3412,Z3412⟩⟩,⟨⟨Z564,(R Z5062 u84 84),Z564,Z564⟩,⟨(R u1 Z1677 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨Z780,(R (R Z5187 u84 84) u117 117),Z780,Z780⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5813 u117 117) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z2815 126),Z7091,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4764 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5391 u109 109),Z1106,Z1106⟩,⟨Z2226,(R Z6192 u75 75),Z2226,Z2226⟩,⟨(R (R u62 Z3194 62) u64 64),Z7419,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z461,(R Z4958 u109 109),Z461,Z461⟩,⟨Z1359,(R (R Z5586 u93 93) u127 127),Z1359,Z1359⟩,⟨(R u126 Z2390 126),(R Z6532 u55 55),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7778,Z3458,Z3458⟩⟩,⟨⟨Z621,(R (R Z5094 u84 84) u109 109),Z621,Z621⟩,⟨(R u100 Z1741 100),(R Z5730 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2602 116),Z6893,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),(R (R Z5227 u93 93) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R Z5842 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2938 57),(R (R Z7187 u55 55) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4831 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5432 u32 32) u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨(R (R Z3233 u55 55) u64 64),Z7483,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4989 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1414 28),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6656,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3530,(R Z7845 u55 55),Z3530,Z3530⟩⟩,⟨⟨Z679,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),Z679,Z679⟩,⟨Z1779,(R Z5752 u127 127),Z1779,Z1779⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6926,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3759⟩,⟨⟨Z909,Z5265,Z909,Z909⟩,⟨Z2044,Z5930,Z2044,Z2044⟩,⟨(R u121 Z2958 121),(R Z7222 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z975 28),(R Z5334 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2125 121),Z6043,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R (R Z7286 u55 55) u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4888 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5472 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2286 100),Z6404,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z552 28),(R Z5034 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1553,(R (R Z5633 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2495,(R Z6755 u75 75),Z2495,Z2495⟩,Z3608⟩,⟨⟨(R u7 Z716 7),(R Z5163 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5793 u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u62 Z2777 62),(R Z7030 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1078,Z5371,Z1078,Z1078⟩,⟨Z2187,Z6124,Z2187,Z2187⟩,⟨(R Z3120 u92 92),Z7349,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z405 1),Z4935,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1336 u92 92),(R (R (R Z5518 u32 32) u93 93) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 Z2351 62),Z6476,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7698,Z3422,Z3422⟩⟩,⟨⟨Z585,(R Z5070 u84 84),Z585,Z585⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R (R Z5195 u32 32) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1924,(R Z5818 u109 109),Z1924,Z1924⟩,⟨Z2878,Z7112,Z2878,Z2878⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4771 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5399 u117 117),Z1114,Z1114⟩,⟨(R Z2239 u75 75),(R Z6212 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u126 Z3199 126),Z7440,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z469,(R Z4968 u93 93),Z469,Z469⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5601 u32 32) u96 96),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3472,Z7788,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u100 Z1749 100),Z5735,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6897,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3732⟩,⟨⟨Z859,(R (R Z5237 u32 32) u96 96),Z859,Z859⟩,⟨Z1972,(R (R Z5849 u117 117) u127 127),Z1972,Z1972⟩,⟨(R u57 Z2943 57),(R Z7198 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4835 u32 32) u96 96),Z268,Z268⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5436 u32 32) u96 96),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2269,Z6284,Z2269,Z2269⟩,⟨(R u126 Z3304 126),Z7495,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z489,Z5007,Z489,Z489⟩,⟨Z1455,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1455,Z1455⟩,⟨Z2454,Z6680,Z2454,Z2454⟩,Z3545⟩,⟨⟨Z684,(R Z5138 u84 84),Z684,Z684⟩,⟨(R u100 Z1793 100),Z5759,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2703 116),(R Z6945 u55 55),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3775⟩,⟨⟨(R Z913 u84 84),Z5274,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2055 u36 36),Z5960,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2962 121),(R (R Z7237 u55 55) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z5343 u32 32) u96 96),Z982,Z982⟩,⟨Z2145,Z6057,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7298,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4900 u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5486 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2299,Z6416,Z2299,Z2299⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨(R u28 Z556 28),(R Z5038 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R (R Z5637 u32 32) u96 96) u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2502,Z6789,Z2502,Z2502⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R Z5172 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1866 100),Z5797,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2786 62),(R Z7040 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨Z2191,Z6148,Z2191,Z2191⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7382 u55 55),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4944 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u92 92),(R (R Z5558 u93 93) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 Z2360 62),Z6500,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z7717 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5081 u84 84),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨Z2567,(R Z6838 u55 55),Z2567,Z2567⟩,Z3691⟩,⟨⟨Z811,(R (R Z5209 u32 32) u96 96),Z811,Z811⟩,⟨Z1931,(R (R Z5822 u109 109) u127 127),Z1931,Z1931⟩,⟨(R u116 Z2905 116),Z7141,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4795 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1119,(R Z5412 u117 117),Z1119,Z1119⟩,⟨Z2243,(R (R Z6232 u55 55) u75 75),Z2243,Z2243⟩,⟨(R u126 Z3204 126),Z7457,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z476,(R (R Z4981 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1397 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2405,Z6604,Z2405,Z2405⟩,⟨Z3503,(R Z7802 u55 55),Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R (R Z5114 u84 84) u93 93) u127 127),Z653,Z653⟩,⟨(R u100 Z1753 100),(R Z5739 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2643 116),(R Z6903 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3738⟩,⟨⟨Z879,(R (R Z5241 u32 32) u96 96),Z879,Z879⟩,⟨Z1976,(R Z5858 u117 117),Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R Z7203 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨Z292,Z4861,Z292,Z292⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5440 u32 32) u96 96),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u100 Z2273 100),Z6308,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3319,Z7516,Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z5011 u127 127),Z503,Z503⟩,⟨Z1470,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1470,Z1470⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,Z3551⟩,⟨⟨Z692,(R Z5142 u84 84),Z692,Z692⟩,⟨(R u100 Z1845 100),(R Z5766 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6965,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3782⟩,⟨⟨Z921,Z5292,Z921,Z921⟩,⟨(R u100 Z2073 100),Z5980,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7257 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4313 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4427 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z954 87),(R Z5308 u117 117),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u57 Z2093 57),Z6012,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7264 u55 55) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4871,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1205 u23 23),Z5457,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2278,Z6340,Z2278,Z2278⟩,⟨Z3328,Z7557,Z3328,Z3328⟩⟩,⟨⟨Z519,(R Z5020 u127 127),Z519,Z519⟩,⟨(R u62 Z1510 62),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2480 u64 64),Z6725,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3581⟩,⟨⟨Z701,(R (R Z5149 u84 84) u109 109),Z701,Z701⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5773 u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2740 u55 55),Z7005,(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3801⟩⟩,⟨⟨⟨Z35,Z4579,Z35,Z35⟩,⟨(R Z1044 u23 23),(R (R (R Z5348 u32 32) u96 96) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7316,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4913 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1291 28),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3386,Z7661,Z3386,Z3386⟩⟩,⟨⟨Z561,Z5054,Z561,Z561⟩,⟨(R u1 Z1666 1),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,Z3639⟩,⟨⟨Z771,(R (R Z5182 u84 84) u127 127),Z771,Z771⟩,⟨Z1893,Z5809,Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z7064,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4759 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z5386 u117 117),Z1101,Z1101⟩,⟨Z2210,(R Z6182 u75 75),Z2210,Z2210⟩,⟨(R u62 Z3191 62),Z7407,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,(R (R Z4953 u32 32) u96 96),Z453,Z453⟩,⟨(R u28 Z1351 28),(R (R Z5564 u93 93) u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u62 Z2368 62),Z6521,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7731 u55 55),Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z5091 u84 84),Z609,Z609⟩,⟨(R Z1738 u36 36),(R Z5721 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2586 u52 52),Z6889,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3712⟩,⟨⟨(R u65 Z840 65),Z5219,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1954,Z1954⟩,⟨(R u116 Z2923 116),(R Z7173 u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4828 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5420 u93 93),Z1126,Z1126⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨(R u126 Z3210 126),(R Z7473 u55 55),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z481,(R (R Z4986 u32 32) u96 96),Z481,Z481⟩,⟨(R u28 Z1408 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2417,Z6636,Z2417,Z2417⟩,⟨Z3522,(R Z7826 u55 55),Z3522,Z3522⟩⟩,⟨⟨Z675,(R (R (R Z5120 u32 32) u84 84) u96 96),Z675,Z675⟩,⟨Z1758,(R Z5747 u117 117),Z1758,Z1758⟩,⟨Z2665,(R (R Z6916 u55 55) u75 75),Z2665,Z2665⟩,Z3755⟩,⟨⟨Z899,(R (R (R Z5246 u32 32) u96 96) u127 127),Z899,Z899⟩,⟨(R u7 Z1992 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7219 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4443 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5325,Z971,Z971⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R (R Z7277 u55 55) u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4881 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,Z5466,Z1235,Z1235⟩,⟨(R u100 Z2283 100),Z6359,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3341,Z7584,Z3341,Z3341⟩⟩,⟨⟨(R u28 Z549 28),(R Z5029 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u126 Z1544 126),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2489,(R Z6749 u75 75),Z2489,Z2489⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R (R Z5156 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1857 100),Z5786,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2745 u55 55),Z7024,(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4639 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5363,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2183,(R Z6104 u75 75),Z2183,Z2183⟩,⟨(R (R Z3092 u52 52) u64 64),Z7337,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4924 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1313,Z1313⟩,⟨Z2320,Z6464,Z2320,Z2320⟩,⟨Z3413,Z7675,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z5065 u84 84) u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1689 65),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R Z782 u32 32),(R (R Z5188 u84 84) u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5815 u127 127),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z7098,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R Z4765 u84 84),Z87,Z87⟩,⟨Z1109,(R (R Z5393 u109 109) u117 117),Z1109,Z1109⟩,⟨Z2236,(R Z6198 u75 75),Z2236,Z2236⟩,⟨(R u126 Z3195 126),Z7428,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z462,Z4959,Z462,Z462⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5598 u32 32) u96 96),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u126 Z2391 126),Z6572,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z7779,Z3469,Z3469⟩⟩,⟨⟨Z623,(R Z5095 u84 84),Z623,Z623⟩,⟨Z1743,(R (R Z5731 u109 109) u127 127),Z1743,Z1743⟩,⟨Z2611,Z6894,Z2611,Z2611⟩,Z3719⟩,⟨⟨(R u65 Z849 65),(R (R Z5231 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z5845,Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R Z7189 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3884⟩⟩,⟨⟨⟨Z247,(R (R Z4832 u32 32) u96 96),Z247,Z247⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5433 u32 32) u96 96),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2261,Z6276,Z2261,Z2261⟩,⟨(R Z3234 u64 64),(R Z7485 u55 55),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z486,(R (R (R Z4990 u32 32) u96 96) u127 127),Z486,Z486⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5614 u32 32) u96 96),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6660,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3531,(R Z7850 u55 55),Z3531,Z3531⟩⟩,⟨⟨Z680,(R (R (R Z5124 u32 32) u84 84) u96 96),Z680,Z680⟩,⟨(R Z1787 u36 36),(R Z5753 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2697 116),Z6928,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3762⟩,⟨⟨Z910,Z5266,Z910,Z910⟩,⟨(R Z2052 u36 36),Z5942,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2959 121),(R Z7223 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4459 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5338 u93 93),Z976,Z976⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z7287 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4896,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5474,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2287,Z6405,Z2287,Z2287⟩,⟨Z3355,Z7599,Z3355,Z3355⟩⟩,⟨⟨Z553,(R (R Z5035 u109 109) u127 127),Z553,Z553⟩,⟨Z1566,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1566,Z1566⟩,⟨Z2499,(R Z6760 u75 75),Z2499,Z2499⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R (R Z5164 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5794 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u62 Z2780 62),Z7031,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4711 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5373,Z1079,Z1079⟩,⟨Z2188,Z6128,Z2188,Z2188⟩,⟨Z3124,Z7366,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u92 92),(R (R (R Z5519 u32 32) u93 93) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 Z2354 62),Z6480,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z7701,Z3424,Z3424⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R (R Z5075 u32 32) u84 84) u96 96),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1706,(R (R Z5650 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5200 u109 109),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1925,(R (R Z5819 u109 109) u117 117),Z1925,Z1925⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z7114,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5402 u127 127),Z1115,Z1115⟩,⟨(R Z2240 u75 75),(R Z6216 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u126 Z3201 126),(R Z7443 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z470,(R (R Z4971 u93 93) u109 109),Z470,Z470⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5602 u32 32) u96 96),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2402,Z6588,Z2402,Z2402⟩,⟨Z3491,Z7791,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u100 Z1750 100),Z5736,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6898,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3733⟩,⟨⟨Z864,(R (R Z5238 u32 32) u96 96),Z864,Z864⟩,⟨Z1973,(R Z5851 u127 127),Z1973,Z1973⟩,⟨(R u57 Z2945 57),(R Z7199 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z4836 u32 32) u96 96),Z269,Z269⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5437 u32 32) u96 96),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u100 Z2270 100),(R Z6292 u55 55),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7503,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z490,(R Z5008 u117 117),Z490,Z490⟩,⟨Z1458,(R (R Z5618 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2455,(R Z6688 u55 55),Z2455,Z2455⟩,Z3546⟩,⟨⟨Z687,(R Z5139 u84 84),Z687,Z687⟩,⟨(R u100 Z1794 100),(R Z5761 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6950,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3776⟩,⟨⟨(R Z914 u84 84),(R Z5276 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z2067 100),(R Z5964 u75 75),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2963 121),(R Z7239 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2149,Z6059,Z2149,Z2149⟩,⟨(R u121 Z3046 121),Z7301,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4903 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2304,Z6424,Z2304,Z2304⟩,⟨Z3375,Z7623,Z3375,Z3375⟩⟩,⟨⟨Z557,Z5039,Z557,Z557⟩,⟨(R Z1579 u23 23),(R (R Z5638 u32 32) u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2503,Z6793,Z2503,Z2503⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R Z5176 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R u62 Z2787 62),(R Z7044 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4751 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1087,Z5380,Z1087,Z1087⟩,⟨Z2194,Z6160,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7384,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4945,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5560 u93 93) u109 109),Z1341,Z1341⟩,⟨(R u62 Z2362 62),Z6508,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z7723,Z3430,Z3430⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5082 u84 84),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1732,(R Z5713 u117 117),Z1732,Z1732⟩,⟨(R Z2581 u52 52),Z6852,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1934,(R Z5826 u109 109),Z1934,Z1934⟩,⟨(R u116 Z2910 116),(R Z7144 u55 55),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z3876⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1121,(R Z5413 u117 117),Z1121,Z1121⟩,⟨Z2245,Z6236,Z2245,Z2245⟩,⟨(R u126 Z3206 126),Z7458,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z477,(R (R Z4982 u32 32) u96 96),Z477,Z477⟩,⟨(R u28 Z1398 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2407,Z6612,Z2407,Z2407⟩,⟨Z3505,(R Z7811 u55 55),Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R (R Z5116 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨(R u100 Z1754 100),Z5740,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2645 116),(R Z6905 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3739⟩,⟨⟨Z882,(R (R Z5242 u32 32) u96 96),Z882,Z882⟩,⟨(R u7 Z1981 7),Z5860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z7204 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z4863,Z293,Z293⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5441 u32 32) u96 96),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2274,Z6316,Z2274,Z2274⟩,⟨Z3322,Z7518,Z3322,Z3322⟩⟩,⟨⟨Z514,Z5016,Z514,Z514⟩,⟨Z1472,(R (R Z5622 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2467,Z6715,Z2467,Z2467⟩,Z3564⟩,⟨⟨Z693,(R Z5145 u84 84),Z693,Z693⟩,⟨(R u100 Z1846 100),Z5769,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2725,Z6973,Z2725,Z2725⟩,Z3784⟩,⟨⟨Z926,(R Z5299 u117 117),Z926,Z926⟩,⟨(R (R Z2080 u72 72) u103 103),Z5984,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7258 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4317 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4431 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7268 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4874,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5458,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u100 Z2279 100),(R Z6348 u55 55),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3333,(R Z7563 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z546,(R Z5021 u109 109),Z546,Z546⟩,⟨(R u62 Z1518 62),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2484,(R Z6731 u75 75),Z2484,Z2484⟩,Z3583⟩,⟨⟨Z702,(R Z5150 u84 84),Z702,Z702⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5779 u117 117),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2741 u55 55),Z7010,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4607 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u23 23),(R (R Z5349 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R u121 Z3060 121),Z7323,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨(R u28 Z1299 28),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2316,(R Z6448 u55 55),Z2316,Z2316⟩,⟨Z3388,(R Z7666 u55 55),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z562 28),(R Z5056 u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1668 1),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z6807,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨Z773,(R Z5185 u84 84),Z773,Z773⟩,⟨Z1895,(R Z5810 u127 127),Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z7078,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4761 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z5389 u127 127),Z1102,Z1102⟩,⟨Z2212,(R Z6184 u75 75),Z2212,Z2212⟩,⟨(R u62 Z3192 62),Z7414,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z456,Z4955,Z456,Z456⟩,⟨Z1352,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1352,Z1352⟩,⟨(R u126 Z2386 126),Z6524,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R Z7775 u55 55),Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z5092 u84 84),Z615,Z615⟩,⟨(R u100 Z1739 100),(R Z5727 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 Z2589 116),Z6890,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1956,(R (R Z5836 u109 109) u127 127),Z1956,Z1956⟩,⟨Z2928,(R Z7179 u75 75),Z2928,Z2928⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4829 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z5423 u93 93) u109 109),Z1127,Z1127⟩,⟨Z2254,Z6264,Z2254,Z2254⟩,⟨Z3230,Z7475,Z3230,Z3230⟩⟩,⟨⟨Z482,(R (R (R Z4987 u32 32) u96 96) u117 117),Z482,Z482⟩,⟨(R u28 Z1409 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2423,Z6644,Z2423,Z2423⟩,⟨Z3524,(R Z7829 u55 55),Z3524,Z3524⟩⟩,⟨⟨Z677,(R (R (R Z5121 u32 32) u84 84) u96 96),Z677,Z677⟩,⟨Z1763,(R Z5748 u117 117),Z1763,Z1763⟩,⟨(R u116 Z2693 116),Z6920,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3756⟩,⟨⟨Z907,Z5262,Z907,Z907⟩,⟨(R u7 Z1995 7),Z5910,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7220 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4447 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2119 121),(R Z6036 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R Z7283 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4882 u109 109) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5467,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2284,Z6368,Z2284,Z2284⟩,⟨Z3351,(R Z7587 u55 55),Z3351,Z3351⟩⟩,⟨⟨Z550,(R Z5030 u109 109),Z550,Z550⟩,⟨(R u126 Z1545 126),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2490,(R Z6751 u75 75),Z2490,Z2490⟩,Z3595⟩,⟨⟨(R u7 Z710 7),(R Z5158 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5790 u109 109),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2772,(R Z7026 u55 55),Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4659 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5367,Z1076,Z1076⟩,⟨Z2185,Z6112,Z2185,Z2185⟩,⟨(R u116 Z3102 116),Z7339,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4927,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1322,Z1322⟩,⟨Z2321,Z6468,Z2321,Z2321⟩,⟨Z3415,(R Z7684 u55 55),Z3415,Z3415⟩⟩,⟨⟨(R u28 Z566 28),(R Z5066 u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1692 65),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6817 u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5816 u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z7101,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R Z5396 u109 109) u127 127),Z1110,Z1110⟩,⟨(R Z2237 u75 75),(R Z6200 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u126 Z3197 126),Z7436,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z466,Z4960,Z466,Z466⟩,⟨(R Z1389 u92 92),(R (R Z5599 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),Z6576,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R Z7781 u55 55),Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z5100 u84 84),Z625,Z625⟩,⟨Z1744,Z5733,Z1744,Z1744⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u65 Z851 65),(R Z5233 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,(R Z5846 u127 127),Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z7193 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3885⟩⟩,⟨⟨⟨Z259,(R (R Z4833 u32 32) u96 96),Z259,Z259⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5434 u32 32) u96 96),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2267 u36 36),Z6280,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3301 126),Z7490,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z487,(R Z5004 u109 109),Z487,Z487⟩,⟨(R u28 Z1418 28),(R (R Z5615 u32 32) u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6664,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3533⟩,⟨⟨Z681,(R (R (R Z5125 u32 32) u84 84) u96 96),Z681,Z681⟩,⟨(R Z1788 u36 36),Z5754,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6931 u55 55),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3763⟩,⟨⟨(R Z911 u84 84),Z5270,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2053 u36 36),(R Z5950 u55 55),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2960 121),(R Z7224 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4461 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z978 28),(R (R Z5341 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨(R u57 Z3031 57),(R (R Z7289 u55 55) u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4898 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5481 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2288 100),Z6408,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z554 28),Z5036,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1569,(R (R Z5635 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2500,Z6773,Z2500,Z2500⟩,Z3610⟩,⟨⟨(R u7 Z720 7),(R (R Z5165 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5795 u109 109) u127 127),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u62 Z2781 62),(R Z7033 u55 55),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4715 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1080,Z5375,Z1080,Z1080⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7367,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4941,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u92 92),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 Z2356 62),Z6484,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z7711 u55 55),Z3425,Z3425⟩⟩,⟨⟨(R Z594 u75 75),(R Z5077 u84 84),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1712,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6833,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3677⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5201,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1926,(R Z5820 u109 109),Z1926,Z1926⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z7119,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4781,Z141,Z141⟩,⟨Z1116,(R Z5404 u117 117),Z1116,Z1116⟩,⟨(R Z2241 u75 75),(R Z6220 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z3202 126),Z7454,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z472,(R Z4977 u93 93),Z472,Z472⟩,⟨(R Z1393 u75 75),(R (R Z5603 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2403,Z6592,Z2403,Z2403⟩,⟨Z3498,(R Z7793 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5108 u84 84) u93 93),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u100 Z1751 100),(R Z5737 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2637 u52 52),(R Z6900 u55 55),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3735⟩,⟨⟨Z875,(R (R (R Z5239 u32 32) u96 96) u109 109),Z875,Z875⟩,⟨Z1974,(R Z5852 u127 127),Z1974,Z1974⟩,⟨(R u57 Z2946 57),(R (R Z7201 u55 55) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4837 u32 32) u96 96) u127 127),Z270,Z270⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5438 u32 32) u96 96),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2271,Z6300,Z2271,Z2271⟩,⟨Z3317,Z7506,Z3317,Z3317⟩⟩,⟨⟨Z491,Z5009,Z491,Z491⟩,⟨Z1461,(R (R Z5619 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2459,(R Z6700 u55 55),Z2459,Z2459⟩,Z3547⟩,⟨⟨Z689,(R (R Z5140 u84 84) u109 109),Z689,Z689⟩,⟨(R u100 Z1799 100),(R Z5762 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6953,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3778⟩,⟨⟨(R Z916 u84 84),(R Z5277 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z2068 100),Z5968,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2964 121),(R Z7244 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R (R Z5345 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z7303,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5495 u117 117),Z1288,Z1288⟩,⟨Z2306,Z6428,Z2306,Z2306⟩,⟨Z3382,Z7634,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z558 28),Z5040,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2504,Z6794,Z2504,Z2504⟩,Z3632⟩,⟨⟨Z758,(R (R Z5177 u84 84) u127 127),Z758,Z758⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R Z7049 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4754 u84 84) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5381 u127 127),Z1088,Z1088⟩,⟨Z2196,(R Z6168 u55 55),Z2196,Z2196⟩,⟨(R u62 Z3182 62),Z7392,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4946,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1346 28),(R (R Z5561 u93 93) u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2364 62),Z6512,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R Z7726 u55 55),Z3443,Z3443⟩⟩,⟨⟨(R Z598 u92 92),(R Z5086 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1734 u36 36),Z5714,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2582 u52 52),(R Z6884 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3707⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R (R Z5827 u109 109) u127 127),Z1937,Z1937⟩,⟨(R u116 Z2916 116),(R Z7157 u55 55),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z3877⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4800 u32 32) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1123,(R (R Z5414 u117 117) u127 127),Z1123,Z1123⟩,⟨Z2246,Z6244,Z2246,Z2246⟩,⟨(R u126 Z3207 126),(R Z7460 u55 55),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z478,(R (R (R Z4983 u32 32) u96 96) u109 109),Z478,Z478⟩,⟨(R u28 Z1402 28),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2411,Z6620,Z2411,Z2411⟩,⟨Z3517,(R Z7814 u55 55),Z3517,Z3517⟩⟩,⟨⟨Z657,(R (R (R Z5117 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u116 Z2646 116),(R Z6906 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3741⟩,⟨⟨Z887,(R (R (R Z5243 u32 32) u96 96) u117 117),Z887,Z887⟩,⟨(R u7 Z1984 7),(R Z5862 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z7206 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4866,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1182,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1182,Z1182⟩,⟨Z2275,Z6328,Z2275,Z2275⟩,⟨Z3323,Z7519,Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z5017 u117 117),Z515,Z515⟩,⟨Z1500,(R (R Z5623 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2472,Z6717,Z2472,Z2472⟩,Z3566⟩,⟨⟨Z695,(R Z5146 u84 84),Z695,Z695⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5770 u117 117),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2726,Z6976,Z2726,Z2726⟩,Z3786⟩,⟨⟨(R Z938 u23 23),Z5300,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7259 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26942 ok26942)
