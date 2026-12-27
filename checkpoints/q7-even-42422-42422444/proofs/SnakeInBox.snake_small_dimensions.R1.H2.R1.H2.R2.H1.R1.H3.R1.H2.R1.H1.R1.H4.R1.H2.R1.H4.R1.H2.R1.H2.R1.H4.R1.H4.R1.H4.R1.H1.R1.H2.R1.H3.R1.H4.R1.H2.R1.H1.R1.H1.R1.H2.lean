import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24804 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929064) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 1117015860944044072) (lf 1318945) (lf 1318945)) (node (lf 1712325) (lf 7674584199774221926408) (lf 1712325) (lf 1712325)) (lf 925773)) (node (node (lf 221195) (lf 1026922976333217803) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 1026919677798596660) (lf 2751782949) (lf 2751782949)) (node (lf 15101206733) (lf 8191147079233580695564) (lf 15101206733) (lf 15101206733)) (lf 17249018103)) (node (node (lf 5570224147) (lf 7822194189957278826520) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 8412724216084984234060) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 8191120065332397817882) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 1677893641) (lf 8855446047466539712540) (lf 1677893641) (lf 1677893641)) (node (lf 12819316918) (lf 1103466580496564236) (lf 12819316918) (lf 12819316918)) (lf 123709890896033) (lf 3424615))) (node (node (node (lf 1204359) (lf 8456044555) (lf 1204359) (lf 1204359)) (node (lf 123156108116112) (lf 819749696221659180) (lf 123156108116112) (lf 123156108116112)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (lf 1974385)) (node (node (lf 112711552835717) (lf 116557293273172) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550758563) (lf 1080962875072053300) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 7010438369321756573716) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 8265060162915189489688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 1080980467258097748) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7969786161343779700768) (lf 14564368537) (lf 14564368537)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 954862082686615592) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161600707) (lf 1103489670777962516) (lf 14161600707) (lf 14161600707)) (lf 1859747) (lf 3187075))) (node (node (node (lf 2483200005) (lf 1026919680415924276) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 1116987273641672748) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989720716) (lf 6272568601973985820684) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007267)) (node (node (lf 1187979) (lf 131948912263179) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8412679167994082541622) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 7674566193072293806102) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 1008889887871205400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434217) (lf 1026943867054456922) (lf 434217) (lf 434217)) (node (lf 14832804045) (lf 7969849215037097885734) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 18143888236565) (lf 1080963973643681832) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674949) (lf 1103500666699710496) (lf 15369674949) (lf 15369674949)) (lf 16040911015) (lf 819738698689216523))) (node (node (node (lf 581639) (lf 1026920777309929483) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 8412634130898297126964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8781343810401557757964) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 5436219409) (lf 131949851967499) (lf 5436219409) (lf 5436219409)) (node (lf 131953275011216) (lf 9150620988537844842550) (lf 131953275011216) (lf 131953275011216)) (node (lf 135804116066455) (lf 7674728322658879438870) (lf 135804116066455) (lf 135804116066455)) (lf 3326231)) (node (node (lf 963853893275631750) (lf 8855247889082935050268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816351084699) (lf 1117024657439916144) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269340878) (lf 7969885249331675054128) (lf 123160269340878) (lf 123160269340878)) (lf 3424599)) (node (node (lf 121506840682637) (lf 1080980466318344232) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503777987) (lf 1103496271471706186) (lf 15503777987) (lf 15503777987)) (lf 2040039) (lf 963856091224653852)))) (node (node (node (node (lf 155659) (lf 123151745089547) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 1117018059967332392) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777873) (lf 8191102041038283653128) (lf 1777873) (lf 1777873)) (lf 630829)) (node (node (lf 1269899) (lf 102263910547514) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 8412724202890844700724) (lf 2751782921) (lf 2751782921)) (node (lf 16175079633) (lf 8191210129628363997196) (lf 16175079633) (lf 16175079633)) (lf 2105565)) (node (node (lf 14161191059) (lf 9150359763266782461976) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9150611993433217990732) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 7453340374375221149722) (lf 14564384981) (lf 14564384981)) (lf 3162411)) (node (node (lf 5972893705) (lf 810742494416699432) (lf 5972893705) (lf 5972893705)) (node (lf 401441) (lf 1103489670241091596) (lf 401441) (lf 401441)) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 1335435) (lf 1008900880973791243) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 5436448837) (lf 6124985642184786214924) (lf 5436448837) (lf 5436448837)) (lf 17248952559)) (node (node (lf 7527046280383705464964) (lf 1008923973335646294) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 8264979114614571089974) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 7010483405318030360596) (lf 48933972254741) (lf 48933972254741)) (lf 3318163)) (node (node (lf 117110136283283) (lf 8265096191712208519192) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 1117010363385856086) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 7969885240535582031904) (lf 136904298930329) (lf 136904298930329)) (lf 3350935)) (node (node (lf 972865490711117960) (lf 1026919677798285352) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8338874188302428700867) (lf 1103472078725873686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369543845) (lf 3383707))) (node (node (node (lf 10000343173) (lf 98965107228724) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 9150611975841031946284) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 7305586270103599759372) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 1695879) (lf 1080987063388209163) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1026920777310224438) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 8191102048734865047574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244303)) (node (node (lf 30238650343447) (lf 774704900767809564) (lf 30238650343447) (lf 30238650343447)) (node (lf 335897) (lf 125352782102618) (lf 335897) (lf 335897)) (node (lf 1826911) (lf 7969930279830390702118) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 10477894764999764770828) (lf 1026922976333217832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 117111747289221) (lf 1103490771363348516) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 1008889885857349643))) (node (node (node (lf 1630343) (lf 1080963973643681803) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 8265096207105371308084) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 7453205258689818394636) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 14026940557) (lf 8855139800492854706200) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1116992771602710582) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 7674755344256643710998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326235)) (node (node (lf 1253401) (lf 8855256896282189807644) (lf 1253401) (lf 1253401)) (node (lf 102816283967642) (lf 1103472077786349576) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967029966) (lf 8781623053369664536624) (lf 14967029966) (lf 14967029966)) (lf 3391835)) (node (node (lf 990878240020267148) (lf 1008923970718318632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 7969624018563054534664) (lf 127008023044291) (lf 127008023044291)) (lf 2040049) (lf 1116978478555529244)))) (node (node (node (node (lf 548883) (lf 126452897726504) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 1117024657037197352) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 8781442887394336833544) (lf 1663051) (lf 1663051)) (lf 69826438291503)) (node (node (lf 80999653353768227677749252) (lf 1117004866834595916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 1008905281033994292) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 8781541968785162420236) (lf 1728595) (lf 1728595)) (lf 1720444884563640414)) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 12013756563) (lf 12013756563)) (node (lf 134152566636692) (lf 8265105231896812109908) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 8191327230915257237530) (lf 136904298930391) (lf 136904298930391)) (lf 3326251)) (node (node (lf 88520954929289) (lf 963864884028997672) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 1103503963892465676) (lf 5033730115) (lf 5033730115)) (lf 6913040483) (lf 3424627))) (node (node (node (lf 1597603) (lf 837768496066019380) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (lf 17248952529)) (node (node (lf 647185) (lf 1035945571099918422) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 7969849205141493235732) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178761)) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 9150593984532266614870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275530) (lf 8781623044573571514400) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 98964502642728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 1103472078994309146) (lf 13758931139) (lf 13758931139)) (lf 56631493189671) (lf 3539327))) (node (node (node (lf 13221601413) (lf 918834384642424843) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 819754094268170292) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 5903651734897633214476) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 2214731789) (lf 1035953265466703883) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8855446061760190873654) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 8781442895090918227990) (lf 122610110881943) (lf 122610110881943)) (lf 3178773)) (node (node (lf 84023517546404981246148614) (lf 963856087935942684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308763640348606488) (lf 9150612004428334268512) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 69825498701911) (lf 7453340383171314171946) (lf 69825498701911) (lf 69825498701911)) (lf 3260753)) (node (node (lf 1279039888305586188) (lf 954875276826345512) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687883331) (lf 1103503965503078436) (lf 56630687883331) (lf 56630687883331)) (lf 135805726941351) (lf 83571339624459))) (node (node (node (lf 9740061023700435124228) (lf 100064618856502) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 963869282344288308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396644407632502292496) (lf 8191102043237306908684) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712130791)) (node (node (lf 11879587985) (lf 918817891967893528) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 8191327228716233981974) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 48929945346069) (lf 9150503880653881835548) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341879) (lf 1103490769484300296) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 7969930293024530235454) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 4228128799) (lf 1117010363385823272) (lf 4228128799) (lf 4228128799)) (node (lf 1630405) (lf 7969660047360073564168) (lf 1630405) (lf 1630405)) (lf 16040681643) (lf 98965106622504)))) (node (node (node (node (lf 1138821) (lf 136348502523944) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 8412526040109193527340) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175256455500754599946) (lf 7969930263337716285448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194343)) (node (node (lf 95118293082253) (lf 1008922873824018516) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 1026919679543509044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430150867) (lf 8191291194421656813580) (lf 14430150867) (lf 14430150867)) (lf 17249018081)) (node (node (lf 46732801155093) (lf 9150404799263056248856) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309015) (lf 9150593983432754987092) (lf 4228309015) (lf 4228309015)) (node (lf 136903762043033) (lf 8191102054232423186464) (lf 136903762043033) (lf 136903762043033)) (lf 3309873)) (node (node (lf 119307817394325) (lf 1116987273641295912) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624713411) (lf 1103472078591655956) (lf 13624713411) (lf 13624713411)) (lf 1892579) (lf 3408249))) (node (node (node (lf 1409359877) (lf 98962086723595) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989769924) (lf 7969660049559096819724) (lf 990906280989769924) (lf 990906280989769924)) (lf 811091)) (node (node (lf 385055) (lf 117656804900950) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 8265096208204882935862) (lf 95119165653132) (lf 95119165653132)) (node (lf 9002984002601856041108) (lf 8191327227616722354196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 117108525670533) (lf 83571340165144) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 8855473100950141190230) (lf 8120623157) (lf 8120623157)) (node (lf 12765570287405265141786) (lf 7969786164642314584102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211591)) (node (node (lf 102265051635850) (lf 963870381587218472) (lf 102265051635850) (lf 102265051635850)) (node (lf 125907840311491) (lf 1103472079396962336) (lf 125907840311491) (lf 125907840311491)) (lf 15504007367) (lf 83565568262155))) (node (node (node (lf 1105927) (lf 100064886997046) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 9150404814656219037748) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 7305604284502109274124) (lf 14027448523) (lf 14027448523)) (lf 2007253)) (node (node (lf 3288473609) (lf 1080990361923141643) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 8855464076158700388406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 8191210135125922136086) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 118207768879251) (lf 1116978477548240924) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629402) (lf 9150666049822886068324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 8781505956480817807402) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424597)) (node (node (lf 86322065875085) (lf 112158642372648) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 1103500667370799146) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16711999717) (lf 819740903416971292))) (node (node (node (lf 10268844169) (lf 963872580610506763) (lf 10268844169) (lf 10268844169)) (node (lf 126455045701766) (lf 8855401024664405458996) (lf 126455045701766) (lf 126455045701766)) (node (lf 132505178595533) (lf 7969759128750899150860) (lf 132505178595533) (lf 132505178595533)) (lf 16577781943)) (node (node (lf 1204243) (lf 1026904284635398168) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8855392030659290234956) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 7674566195271317061658) (lf 53332287348761) (lf 53332287348761)) (lf 3260709)) (node (node (lf 1677910025) (lf 963856090620674076) (lf 1677910025) (lf 1677910025)) (node (lf 12819316918) (lf 1103503963624030216) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401457250336) (lf 8781650087062056714310) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440993)) (node (node (lf 6375596059) (lf 136347495645224) (lf 6375596059) (lf 6375596059)) (node (lf 1777863) (lf 8191029983444245594120) (lf 1777863) (lf 1777863)) (lf 15973564586) (lf 100059182333963))))) (node (node (node (node (node (lf 155653) (lf 117656804573224) (lf 155653) (lf 155653)) (node (lf 6509830175) (lf 123153758814248) (lf 6509830175) (lf 6509830175)) (node (lf 1777861) (lf 7969732104954111623176) (lf 1777861) (lf 1777861)) (lf 925741)) (node (node (lf 352267) (lf 1080966172666970123) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1080962874132348980) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948557) (lf 7305766414088694906892) (lf 16174948557) (lf 16174948557)) (lf 17249018073)) (node (node (lf 10134659219) (lf 8264916047727113371672) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 8855446073854818779212) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769369) (lf 7305703371390492999706) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 2214797321) (lf 1008892086894460956) (lf 2214797321) (lf 2214797321)) (node (lf 516145) (lf 1103469879031496716) (lf 516145) (lf 516145)) (lf 123709622460577) (lf 3162479))) (node (node (node (lf 1335431) (lf 819749693805658123) (lf 1335431) (lf 1335431)) (node (lf 123156108083344) (lf 8412535047308448284716) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388921925) (lf 5682263784414951669772) (lf 44535388921925) (lf 44535388921925)) (lf 7584211025)) (node (node (lf 112711552966797) (lf 116556688949259) (lf 112711552966797) (lf 112711552966797)) (node (lf 837764100167843978) (lf 1116991672091082804) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 963886882651390098) (lf 7969669061156398088212) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227907)) (node (node (lf 99516071190675) (lf 9150503878454858579992) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 1026938369496268886) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026649) (lf 8191147090228696973344) (lf 136903762026649) (lf 136903762026649)) (lf 3391803)) (node (node (lf 972865490711134356) (lf 963869282075574312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235342531) (lf 1103496267847827476) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3219847))) (node (node (node (lf 4630683653) (lf 1080962874132037643) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 6493929530858903093260) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 1187975) (lf 9060728922) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8855401025763917086774) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 8191075027137100775446) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 8855464059666025971736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434201) (lf 1080987063388209242) (lf 434201) (lf 434201)) (node (lf 14832803997) (lf 8191210143922015158310) (lf 14832803997) (lf 14832803997)) (lf 3162443)) (node (node (lf 18143888236557) (lf 1116992771199516712) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295801989) (lf 1103475378200330276) (lf 14295801989) (lf 14295801989)) (lf 16577781959) (lf 954846692946640920))) (node (node (node (lf 1122439) (lf 1026920779927552054) (lf 1122439) (lf 1122439)) (node (lf 1026919682161262724) (lf 8855355988668131672116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972619) (lf 6125039685380314759180) (lf 14966972619) (lf 14966972619)) (lf 8121147479)) (node (node (lf 9731940489) (lf 136348502573176) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 1035927978309894198) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798002144061571270) (lf 7453376400973216923670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163)) (node (node (lf 7896026202252887867526) (lf 9150395794262824747036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466155454634) (lf 1103463281693196296) (lf 104466155454634) (lf 104466155454634)) (node (lf 15034212566) (lf 8781541988576371720240) (lf 15034212566) (lf 15034212566)) (lf 3490135)) (node (node (lf 720662262378037388) (lf 1117009263874179112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430101703) (lf 1103500669920936016) (lf 14430101703) (lf 14430101703)) (lf 16712081637) (lf 963856087935844363)))) (node (node (node (node (lf 286731) (lf 125353386082344) (lf 286731) (lf 286731)) (node (lf 6509830173) (lf 125352782102568) (lf 6509830173) (lf 6509830173)) (node (lf 1712265) (lf 7305703361494888349704) (lf 1712265) (lf 1712265)) (lf 1957999)) (node (node (lf 1400971) (lf 954875276826345483) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 8486511179185817124916) (lf 3288670245) (lf 3288670245)) (node (lf 15101206673) (lf 8781505939988143390732) (lf 15101206673) (lf 15101206673)) (lf 2007261)) (node (node (lf 10403111059) (lf 6715425574329711493144) (lf 10403111059) (lf 10403111059)) (node (lf 134152566751396) (lf 9150666036628746534988) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 7969849208440028119066) (lf 136903762043093) (lf 136903762043093)) (lf 3195179)) (node (node (lf 88520954929301) (lf 819749693805658152) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926021586976) (lf 1103492968776024076) (lf 175926021586976) (lf 175926021586976)) (lf 9445746397716005126304) (lf 3309935))) (node (node (node (lf 1597579) (lf 94566456066059) (lf 1597579) (lf 1597579)) (node (lf 3422855203) (lf 8412634126500250615852) (lf 3422855203) (lf 3422855203)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321)) (node (node (lf 139275) (lf 1008923970718318603) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 8412553067204515938358) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 7674566191972782178324) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3350935)) (node (node (lf 86321931657349) (lf 8855392002071987912728) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 117656200626262) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711884953) (lf 7969930276531855818784) (lf 16711884953) (lf 16711884953)) (lf 3375425)) (node (node (lf 1269787) (lf 1035926877187244072) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1103475377260806166) (lf 1613893) (lf 1613893)) (lf 1099004218327990436) (lf 3408255))) (node (node (node (lf 11074084997) (lf 98964502642699) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 9150620983040286703660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449747535) (lf 7453160222693544607756) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 113259362467974) (lf 1117015861950873696) (lf 113259362467974) (lf 113259362467974)) (node (lf 4228243495) (lf 1080963973643976758) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 8781397859094644441110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 47832447000599) (lf 810733698323644444) (lf 47832447000599) (lf 47832447000599)) (node (lf 991273) (lf 1117024657037197402) (lf 991273) (lf 991273)) (node (lf 53332690034775) (lf 8191327237512327004198) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 1279039888305635348) (lf 1080966172666970152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 1103492970386636836) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567) (lf 1080947480969019403))) (node (node (node (lf 1122313) (lf 1080963975456096310) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 8412670159695316156468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 8191075021639542636556) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 10805715081) (lf 774702701744554008) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 7969930271034297679894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389)) (node (node (lf 18143619768341) (lf 9150404801462079504412) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1103473177297993736) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7969876249829001691198) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 990879889489035404) (lf 1026938369496236072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 5534689829625983565832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136355549855972) (lf 1116978478823964700)))) (node (node (node (node (lf 548899) (lf 126450682626059) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 131949851967528) (lf 88521223381137) (lf 88521223381137)) (node (lf 99739700883462732043010058) (lf 7231979435594699227144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503521126143398363182)) (node (node (lf 81000833945388945089052676) (lf 112158642372619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 7969903243938975268876) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382)) (node (node (lf 14161240211) (lf 6863008534118911098904) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 8781650062872800903194) (lf 123709622509721) (lf 123709622509721)) (lf 3375405)) (node (node (lf 119307817394327) (lf 1008900880973791272) (lf 119307817394327) (lf 119307817394327)) (node (lf 5033746499) (lf 1103464382010146836) (lf 5033746499) (lf 5033746499)) (lf 1876195) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 918833289090400308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 7305577262904345001996) (lf 121509793849541) (lf 121509793849541)) (lf 16174948529)) (node (node (lf 253963) (lf 1080981567373705302) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 8412634131997808754742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 8191246162823429537812) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 117108257235077) (lf 9150548914451132366872) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1008923972731666518) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275482) (lf 7674593222366639472676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 837769590141796392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 1103475377529241626) (lf 14295802051) (lf 14295802051)) (lf 61029808136231) (lf 9060024331))) (node (node (node (lf 11074183301) (lf 954863185621057590) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 6125012663782550487052) (lf 6375989319) (lf 6375989319)) (lf 1108019663920054450)) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 9150593966940080570422) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 7231979443291280621590) (lf 119311441649815) (lf 119311441649815)) (lf 3195157)) (node (node (lf 84023517546408279848181766) (lf 1008892084880736284) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1531963) (lf 1026943868799320160) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 7674701312056231444522) (lf 53332690001951) (lf 53332690001951)) (lf 3342673)) (node (node (lf 88521223397525) (lf 1026932871938015272) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027664488512300269574) (lf 1103512761596231716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407143297191) (lf 85764591550475))) (node (node (node (lf 9740061028098481635332) (lf 100064014286859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120685952352403462) (lf 8265105214304626065460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716465226540220432) (lf 7010528436916257636364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712130775)) (node (node (lf 14027071633) (lf 954846689523728408) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1026922978078392378) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 8781650060673777647638) (lf 66526426882133) (lf 66526426882133)) (lf 3522845)) (node (node (lf 18143619768329) (lf 963856088204754972) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341871) (lf 1103492968507588616) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 8781623061066245931070) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 6375612447) (lf 117656200593448) (lf 6375612447) (lf 6375612447)) (node (lf 14564335815) (lf 5903633718300100444168) (lf 14564335815) (lf 14564335815)) (lf 15235375275) (lf 98959536488459)))) (node (node (node (node (lf 1204357) (lf 136347495235595) (lf 1204357) (lf 1204357)) (node (lf 88521156264080) (lf 8855247897879028072492) (lf 88521156264080) (lf 88521156264080)) (node (lf 13893214411) (lf 8191291192222633558024) (lf 13893214411) (lf 13893214411)) (lf 16175194319)) (node (node (lf 112711552868493) (lf 1026937269984591883) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8855473082258443518004) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 8191327223218675843084) (lf 14295916739) (lf 14295916739)) (lf 17248952545)) (node (node (lf 46732801187861) (lf 819738703521300504) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 9150611997831264501844) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 7010528447911373914144) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 119307280490633) (lf 94566456066088) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 1103473178103300116) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3424633))) (node (node (node (lf 2483101701) (lf 1008905281637974068) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 954857687458938924) (lf 12013854883) (lf 12013854883)) (node (lf 936861435992506508) (lf 8191020978444014092300) (lf 936861435992506508) (lf 936861435992506508)) (lf 679987)) (node (node (lf 647199) (lf 117656200593419) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 8412670160794827784246) (lf 96768634421388) (lf 96768634421388)) (node (lf 9003002017000365523092) (lf 7674539171474529533974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 117110136348821) (lf 8412724187497681911832) (lf 117110136348821) (lf 117110136348821)) (node (lf 450601) (lf 1035945570495938646) (lf 450601) (lf 450601)) (node (lf 15101305045) (lf 8191147093527231856678) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 837755303000948874) (lf 100061598367784) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14295867589) (lf 1103475377931894816) (lf 14295867589) (lf 14295867589)) (lf 15504007335) (lf 774702701744422923))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 8412553066105004310580) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448519) (lf 7453178237092054122508) (lf 14027448519) (lf 14027448519)) (lf 2007221)) (node (node (lf 5435957257) (lf 1117019160485757030) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 9150611981338590085174) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 8781505945485701529622) (lf 135804653068487) (lf 135804653068487)) (lf 3227927)) (node (node (lf 118209782161559) (lf 85770363011100) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814563866) (lf 1117018060370149476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424395685918) (lf 7453340386469849055280) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490133)) (node (node (lf 121506572230805) (lf 963886874261880872) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 1103500667773452336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892581) (lf 837755296490422283))) (node (node (node (lf 684626317392527492) (lf 102260621656075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 9150548929844295155764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101206735) (lf 8191120057635816423436) (lf 15101206735) (lf 15101206735)) (lf 16577650871)) (node (node (lf 1543675923) (lf 1080947480969150488) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9150539935839179931724) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 7969741122048971030554) (lf 66526426882073) (lf 66526426882073)) (lf 3309861)) (node (node (lf 48929945346057) (lf 1008892084881145884) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819316918) (lf 1103512759717183496) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401054597152) (lf 8781623070961850581072) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490145)) (node (node (lf 4228112407) (lf 1026943867054456872) (lf 4228112407) (lf 4228112407)) (node (lf 14564253833) (lf 7969687068957837836296) (lf 14564253833) (lf 14564253833)) (lf 15168258218) (lf 100064886702120))))) (node (node (node (node (node (lf 286725) (lf 6040125451) (lf 286725) (lf 286725)) (node (lf 2214830105) (lf 1035953265466703912) (lf 2214830105) (lf 2214830105)) (node (lf 14564237449) (lf 7674593206973476683784) (lf 14564237449) (lf 14564237449)) (lf 827469)) (node (node (lf 614411) (lf 1116994971498381370) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 1116991671688183860) (lf 3288670247) (lf 3288670247)) (node (lf 14027432081) (lf 7453340366678639755276) (lf 14027432081) (lf 14027432081)) (lf 1153058410315284696)) (node (node (lf 10403094675) (lf 8412490000317058220056) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (node (lf 12691792317210438565912) (lf 7674638252865355120666) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3309863)) (node (node (lf 48930482233353) (lf 9150611967044938924060) (lf 48930482233353) (lf 48930482233353)) (node (lf 516129) (lf 1103472078054785036) (lf 516129) (lf 516129)) (lf 141302345375905) (lf 3244399))) (node (node (node (lf 1597575) (lf 837764092583575563) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 5903624713299868942348) (lf 44535388921869) (lf 44535388921869)) (lf 62129856716849)) (node (node (lf 6346382602072256233604) (lf 117656804606038) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 8191029990041315360788) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 117108257235091) (lf 918817895323631640) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 1035945568885227606) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 7969849211738563002400) (lf 16711950553) (lf 16711950553)) (lf 3506491)) (node (node (lf 972861642219094152) (lf 98962086723624) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 1103500665894404116) (lf 14161633475) (lf 14161633475)) (lf 6778560549) (lf 3416479))) (node (node (node (lf 4630814725) (lf 1116991672695062580) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 1008900882987483180) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 7010438364923710062604) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 1695889) (lf 8456454155) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 9150548930943806783542) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 7010510428015306260502) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 9150611964845915668504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991285) (lf 1117015860944044122) (lf 991285) (lf 991285)) (node (lf 14832738461) (lf 8781505954281794551846) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 15944730714125) (lf 100064014286888) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 1103478676735262756) (lf 15369543813) (lf 15369543813)) (lf 16577781927) (lf 963853892201398296))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 1026919682631049348) (lf 9150503893848021368884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040714443) (lf 6272613637970259607564) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 10805715085) (lf 702645107438092312) (lf 10805715085) (lf 10805715085)) (node (lf 16107577488) (lf 9150666024534118629430) (lf 16107577488) (lf 16107577488)) (node (lf 8191327264458147414166) (lf 7674737329858134196246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244315)) (node (node (lf 963870386017198214) (lf 6863008536317934354460) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 104466155454618) (lf 1103464381204840456) (lf 104466155454618) (lf 104466155454618)) (node (lf 15034212558) (lf 7969930285327948841008) (lf 15034212558) (lf 15034212558)) (lf 3277145)) (node (node (lf 990879889489084564) (lf 116556688949288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503843527) (lf 5460866824533992112136) (lf 15503843527) (lf 15503843527)) (lf 1974501) (lf 85767946993675)))) (node (node (node (node (lf 548875) (lf 125351036780555) (lf 548875) (lf 548875)) (node (lf 6509830169) (lf 1080990361923141672) (lf 6509830169) (lf 6509830169)) (node (lf 1777801) (lf 7969786148149640167432) (lf 1777801) (lf 1777801)) (lf 69826572574823)) (node (node (lf 1663115) (lf 112156226453515) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 8855446060660679245876) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353681) (lf 7453376395475658784780) (lf 132506252353681) (lf 132506252353681)) (lf 17181868252)) (node (node (lf 12013723795) (lf 8412526029114077249560) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751380) (lf 1117004866230616140) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441764505) (lf 7969930273233320935450) (lf 119311441764505) (lf 119311441764505)) (lf 3244331)) (node (node (lf 84122774184073) (lf 918828887084204072) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 1103496267310956556) (lf 1597507) (lf 1597507)) (lf 9445746397715736690848) (lf 3342703))) (node (node (node (lf 1335443) (lf 819754097288069172) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 8855355984270085161004) (lf 6644080675) (lf 6644080675)) (node (lf 5436448781) (lf 6493920523659648335884) (lf 5436448781) (lf 5436448781)) (lf 16175194289)) (node (node (lf 253969) (lf 1026938371845161046) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 7969714097152671875092) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3449251)) (node (node (lf 99516339658901) (lf 9150539907251877609496) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 8412724221582542372950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9150593986187843240088) (lf 8781587015776552484896) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3408193)) (node (node (lf 50031738724379) (lf 1080962874132037672) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 1103500666028621846) (lf 55531042086981) (lf 55531042086981)) (lf 1892455) (lf 3441023))) (node (node (node (lf 10000375941) (lf 837769590141796363) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 9150666019036560490540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 7674521151578461880332) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 1187857) (lf 123154363039840) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 1116992771199811638) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 7010555464011580047382) (lf 119311441748119) (lf 119311441748119)) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 819740897712603164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 991257) (lf 131949851967578) (lf 991257) (lf 991257)) (node (lf 69825498701915) (lf 8781623047872106397734) (lf 69825498701915) (lf 69825498701915)) (lf 3211601)) (node (node (lf 1279039888305635340) (lf 1116994970222805032) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 1103496268921569316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 127008828350631) (lf 1116976279532273688))) (node (node (node (lf 79790579942186610048679940) (lf 1116992772206690358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 8855392017465150701620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 8781370831999322030092) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 11879456905) (lf 810731499300388888) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 963872583295090746) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8191291199919214952470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 13745439023113) (lf 819740902544556060) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 1103475376321282056) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018385) (lf 7969885257028256448574) (lf 53332690018385) (lf 53332690018385)) (lf 3539291)) (node (node (lf 2214846491) (lf 1035945568885194792) (lf 2214846491) (lf 2214846491)) (node (lf 14027382981) (lf 5903624711100845686792) (lf 14027382981) (lf 14027382981)) (lf 16040878283) (lf 85770362912779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 136347898544168) (lf 123705863938201) (lf 123705863938201)) (node (lf 12175202411205714526218) (lf 7969849198544423469064) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13503584177088541343790)) (node (node (lf 81000834017446539126980612) (lf 963886877550231636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 8855464075059188760628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8191264172823892541452) (lf 6107603027) (lf 6107603027)) (lf 1720444884563509310)) (node (node (lf 7748434236364146507923) (lf 8412535036313332006936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405351) (lf 1008922871206723668) (lf 3691405351) (lf 3691405351)) (node (lf 16711885015) (lf 7010510433512864399392) (lf 16711885015) (lf 16711885015)) (lf 3506477)) (node (node (lf 119307280507017) (lf 1026915279751708712) (lf 119307280507017) (lf 119307280507017)) (node (lf 5570617411) (lf 1103466581033435156) (lf 5570617411) (lf 5570617411)) (lf 15369789635) (lf 3252619))) (node (node (node (lf 1089541) (lf 918833285130780683) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 8486457131592242069548) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 7453151215494289850380) (lf 112713566560397) (lf 112713566560397)) (lf 1153054011731607728)) (node (node (lf 385035) (lf 1080981565829988363) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 8855355989767643299894) (lf 96768634470564) (lf 96768634470564)) (node (lf 9003002018649834406084) (lf 7674755343157132083220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227913)) (node (node (lf 117110136316053) (lf 963853891597418520) (lf 117110136316053) (lf 117110136316053)) (node (lf 450613) (lf 9150611998930776129622) (lf 450613) (lf 450613)) (node (lf 1558297154224209946) (lf 7969849213937586257956) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195205)) (node (node (lf 102814874558611) (lf 918834384642424872) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369543875) (lf 1103496268250480666) (lf 15369543875) (lf 15369543875)) (lf 13208400242012121219110) (lf 136348502523915))) (node (node (node (lf 13221666949) (lf 963870384875814966) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 8412535051706494795828) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (lf 2040053)) (node (node (lf 5435957261) (lf 1117018061242564708) (lf 5435957261) (lf 5435957261)) (node (lf 7583703085) (lf 1008906380545622070) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 7305766419586253045782) (lf 122609976631495) (lf 122609976631495)) (lf 3277077)) (node (node (lf 84023517546408279781031942) (lf 1026906483658653724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 9150666047623862812768) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7969849217236121141290) (lf 69825364451415) (lf 69825364451415)) (lf 3375445)) (node (node (lf 88521223397517) (lf 1080976068271767592) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106338197510) (lf 1103500667102363686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135805189808295) (lf 810733703893778460))) (node (node (node (lf 9740061028098951421958) (lf 100064887291958) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875298467) (lf 8412679166894570913844) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716473473078771728) (lf 7305676342096147333132) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130743)) (node (node (lf 14027202705) (lf 963853888912687128) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1035930177333149754) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 6272613645666841002010) (lf 48934106603545) (lf 48934106603545)) (lf 3277089)) (node (node (lf 2214797335) (lf 8265105201110486532124) (lf 2214797335) (lf 2214797335)) (node (lf 8523341855) (lf 1103496267042521096) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 8781560015069509140550) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 2080595991) (lf 125351037190184) (lf 2080595991) (lf 2080595991)) (node (lf 1712327) (lf 7010438362724686807048) (lf 1712327) (lf 1712327)) (lf 15973761226) (lf 98965375057960)))) (node (node (node (node (lf 1335429) (lf 136348770959400) (lf 1335429) (lf 1335429)) (node (lf 1008894837687255184) (lf 9150395803058917769260) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980291) (lf 8191327221019652587528) (lf 13758980291) (lf 13758980291)) (lf 16040911055)) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 9150620987438333214772) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 8781650055176219508748) (lf 14295916691) (lf 14295916691)) (lf 141303889133792)) (node (node (lf 46732801122309) (lf 837753102030815256) (lf 46732801122309) (lf 46732801122309)) (node (lf 7986405415) (lf 8855473099850629562452) (lf 7986405415) (lf 7986405415)) (node (lf 123709622493337) (lf 7305703374689027883040) (lf 123709622493337) (lf 123709622493337)) (lf 3178809)) (node (node (lf 119307817394313) (lf 819754091852234792) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235326147) (lf 1103475377126588436) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1026919680147488820) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 8412679162496524402732) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769868) (lf 8781316788803793485836) (lf 990906280989769868) (lf 990906280989769868)) (lf 1666396739890462770)) (node (node (lf 647215) (lf 123151745499147) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8855392018564662329398) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 7010483406417541988374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178765)) (node (node (lf 117110136283269) (lf 8855446045267516456984) (lf 117110136283269) (lf 117110136283269)) (node (lf 450585) (lf 9150666042126304673878) (lf 450585) (lf 450585)) (node (lf 15101305037) (lf 8781442903887011250214) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 102264984453258) (lf 1008906378532012072) (lf 102264984453258) (lf 102264984453258)) (node (lf 15369609413) (lf 1103489671583268896) (lf 15369609413) (lf 15369609413)) (lf 16577847527) (lf 810731504870522904))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 8855274923874838855732) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966989007) (lf 7674539165976971395084) (lf 14966989007) (lf 14966989007)) (lf 2023543)) (node (node (lf 3288604689) (lf 1117019159478976523) (lf 3288604689) (lf 3288604689)) (node (lf 11879678096) (lf 1026920779055136822) (lf 11879678096) (lf 11879678096)) (node (lf 122609976533143) (lf 7305793441184017317910) (lf 122609976533143) (lf 122609976533143)) (lf 3277079)) (node (node (lf 118209782145171) (lf 9150359765465805717532) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 1080990362862747750) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 7969849220534656024624) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359063)) (node (node (lf 121506572230797) (lf 1008922871206674472) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893165251) (lf 1103500668712976446) (lf 13893165251) (lf 13893165251)) (lf 16712081639) (lf 837755301926486044))) (node (node (node (lf 1138699) (lf 102263910252602) (lf 1138699) (lf 1138699)) (node (lf 126456052375686) (lf 963869284760207412) (lf 126456052375686) (lf 126456052375686)) (node (lf 16174948559) (lf 8781415867995595816972) (lf 16174948559) (lf 16174948559)) (lf 2039929)) (node (node (lf 1812111379) (lf 1116976278524985368) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 8855401037858544992332) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 7674611231267590848538) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 5972893719) (lf 85770363420700) (lf 5972893719) (lf 5972893719)) (node (lf 1564858) (lf 1103463281961631756) (lf 1564858) (lf 1564858)) (node (lf 123710025179345) (lf 8781650096957661364312) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 6375596055) (lf 1035951066443415592) (lf 6375596055) (lf 6375596055)) (node (lf 1630345) (lf 7010483398720960593928) (lf 1630345) (lf 1630345)) (lf 130857051963562) (lf 102258474024971))))) (node (node (node (node (node (lf 548869) (lf 123154362794024) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 1080989262411497512) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613961) (lf 7969741112153366380552) (lf 1613961) (lf 1613961)) (lf 827437)) (node (node (lf 1155211) (lf 102263037575179) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 98964502954036) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353741) (lf 7969849200743446724620) (lf 132506252353741) (lf 132506252353741)) (lf 2105589)) (node (node (lf 12013707411) (lf 8855211858086892765208) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8855464088253328293964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 8191147086930162090010) (lf 123709622509781) (lf 123709622509781)) (lf 3326247)) (node (node (lf 5972959257) (lf 1080949680932519964) (lf 5972959257) (lf 5972959257)) (node (lf 4228259873) (lf 1103473177566429196) (lf 4228259873) (lf 4228259873)) (lf 9445746397716005191888) (lf 3260783))) (node (node (node (lf 1204363) (lf 94564040146955) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 9150404810258172526636) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (lf 7583965233)) (node (node (lf 7526974222789667537028) (lf 117653784674315) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 7896044233139708969014) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 7010456383720266088468) (lf 46734814781461) (lf 46734814781461)) (lf 3260675)) (node (node (lf 99516339626131) (lf 7896161310237346398232) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 1080981565830021206) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 8191210140623480274976) (lf 15101272217) (lf 15101272217)) (lf 3522875)) (node (node (lf 972865490711134344) (lf 1008905279020367912) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235375299) (lf 1103469879702585366) (lf 15235375299) (lf 15235375299)) (lf 1603336999258325028) (lf 3359103))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 8855464070661142249516) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 7231799293808627335180) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 1695883) (lf 1026943867054456843) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 963870384271835190) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7969741119849947774998) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 1237015) (lf 9150666008041444212760) (lf 1237015) (lf 1237015)) (node (lf 8120606761) (lf 1117018059967332442) (lf 8120606761) (lf 8120606761)) (node (lf 1008927826794610844) (lf 8191246172719034187814) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244363)) (node (node (lf 18143888187405) (lf 1008908577555300392) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 1103489671851704356) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 1008889888475185176))) (node (node (node (lf 1368199) (lf 1080963975187660854) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 7896161325630509187124) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 7010483400919983849484) (lf 14966972615) (lf 14966972615)) (lf 8523800663)) (node (node (lf 11879456909) (lf 8412417942723020161048) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1080963974583681078) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 7969885235038023893014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083)) (node (node (lf 963870385950048390) (lf 8412535038512355262492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466155389082) (lf 1103469878763061256) (lf 104466155389082) (lf 104466155389082)) (node (lf 123160269340878) (lf 8191327243009885143088) (lf 123160269340878) (lf 123160269340878)) (lf 3359067)) (node (node (lf 990879889489084556) (lf 117653784674344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 7453115184498247565320) (lf 15503909063) (lf 15503909063)) (lf 2040037) (lf 1008892084880637963)))) (node (node (node (node (lf 286739) (lf 125353654517800) (lf 286739) (lf 286739)) (node (lf 6509830161) (lf 1117019159478976552) (lf 6509830161) (lf 6509830161)) (node (lf 972891882010476680) (lf 8191147077034557440008) (lf 972891882010476680) (lf 972891882010476680)) (lf 69826572574767)) (node (node (lf 1155085) (lf 1008918473160097803) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 9150593965840568942644) (lf 2751766537) (lf 2751766537)) (node (lf 8855446076609906966672) (lf 8191246158425383026700) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 69826438225983)) (node (node (lf 14161207443) (lf 8855247886883911794712) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 963886874530332756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 8191291202118238208026) (lf 15101272279) (lf 15101272279)) (lf 3309867)) (node (node (lf 119307280507029) (lf 954857684640038952) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 1103500665357533196) (lf 4765294659) (lf 4765294659)) (lf 9445746396616225063072) (lf 3391859))) (node (node (node (lf 1597587) (lf 819754097556504628) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7010429357724455305228) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363505)) (node (node (lf 385041) (lf 1026938369496236043) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 8855274924974350483510) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 7010528441314304147476) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3383707)) (node (node (lf 117108525703317) (lf 963853889181499416) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 8855446079352376918102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909840411) (lf 8191327234213792120864) (lf 52232909840411) (lf 52232909840411)) (lf 3506497)) (node (node (lf 50031738740763) (lf 1116991671687872552) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953940561512599404548) (lf 1103469879971020826) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029808365607) (lf 3506559))) (node (node (node (lf 11074117765) (lf 837769595577647158) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 1116987274044571692) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989323) (lf 8781325796003048243212) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 1140957193) (lf 123153758814219) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8412724203990356328502) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 7674638250666331865110) (lf 122610110881991) (lf 122610110881991)) (lf 3326223)) (node (node (lf 84023517438318590189256710) (lf 954848888546983964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120508441) (lf 8855464099248444571744) (lf 8120508441) (lf 8120508441)) (node (lf 53332690001999) (lf 8781650069469870669862) (lf 53332690001999) (lf 53332690001999)) (lf 3244369)) (node (node (lf 1279038238836817932) (lf 102263037575208) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 1103500666968145956) (lf 1630279) (lf 1630279)) (lf 135805726941383) (lf 83571944439832))) (node (node (node (lf 9739988966106397196292) (lf 1116992772475125814) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 9150539922645040398388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 7453232280287582666764) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 14026940553) (lf 819738698689347608) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 1008908579568877626) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 8781587010278994346006) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 1677910037) (lf 837755301054070812) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 1103489669972656136) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 8781541996272953114686) (lf 53332690018337) (lf 53332690018337)) (lf 3162463)) (node (node (lf 2214846487) (lf 1080981565829988392) (lf 2214846487) (lf 2214846487)) (node (lf 14564253893) (lf 7010429355525432049672) (lf 14564253893) (lf 14564253893)) (lf 16040878251) (lf 94560953106443)))) (node (node (node (node (lf 1106053) (lf 131950455947304) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 7527082324569524437036) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500821782538) (lf 8191246156226359771144) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13503584176538181550126)) (node (node (lf 81000834017453136398098442) (lf 963886874261880843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994466657705893576714) (lf 9150611980239078457396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 8781559983183671934988) (lf 6107619411) (lf 6107619411)) (lf 17249018097)) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 8412724220483030745172) (lf 4228309031) (lf 4228309031)) (node (lf 14564384921) (lf 7969741125347505913888) (lf 14564384921) (lf 14564384921)) (lf 3244337)) (node (node (lf 88520954912905) (lf 1080958476085461032) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 1103469879568367636) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 3375481))) (node (node (node (lf 872488965) (lf 963869285364187188) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 8855392013067104190508) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 7674512144379207122956) (lf 114912724033677) (lf 114912724033677)) (lf 974899)) (node (node (lf 647179) (lf 1117010364392734806) (lf 647179) (lf 647179)) (node (lf 96768634470540) (lf 9150503894947532996662) (lf 96768634470540) (lf 96768634470540)) (node (lf 9003002018649834406036) (lf 7969930269934786052116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260681)) (node (node (lf 99516339626117) (lf 1008889885857890328) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421721) (lf 1026938371241181270) (lf 3691421721) (lf 3691421721)) (node (lf 1558295504352788506) (lf 7010555472807673069606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162439)) (node (node (lf 85772310036618) (lf 954863182198259752) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 1103500666297057306) (lf 117111747289283) (lf 117111747289283)) (lf 16040911075) (lf 83571943735320))) (node (node (node (lf 13221798021) (lf 100061598367755) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 8855256909476329340980) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 7010456379322219577356) (lf 7449862223) (lf 7449862223)) (lf 2007269)) (node (node (lf 2214731785) (lf 125352782102539) (lf 2214731785) (lf 2214731785)) (node (lf 7583703081) (lf 8486529194683838267446) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631447) (lf 7969849206241004863510) (lf 122609976631447) (lf 122609976631447)) (lf 3162391)) (node (node (lf 100615582834835) (lf 1080949679992406044) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629418) (lf 1080987064327864416) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 8191210146121038413866) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 121506840682651) (lf 1117004865827602472) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736550504384708614) (lf 1103496269324222506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870067985174806694) (lf 819740897712504843))) (node (node (node (lf 10268778629) (lf 918836583665713163) (lf 10268778629) (lf 10268778629)) (node (lf 100066766635142) (lf 8486466143189543338036) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448525) (lf 7453250294686092181516) (lf 14027448525) (lf 14027448525)) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 1008889885857480728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 1116994970625966138) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7010483408616565243930) (lf 66526963769431) (lf 66526963769431)) (lf 3195173)) (node (node (lf 48930482233367) (lf 9150548916650155622428) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 1103500665089097736) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 8191327255104513048646) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408225)) (node (node (lf 4228112411) (lf 131948912263208) (lf 4228112411) (lf 4228112411)) (node (lf 14027382921) (lf 7969669054559328321544) (lf 14027382921) (lf 14027382921)) (lf 15973761194) (lf 100064618266664)))) (node (node (node (node (lf 1597573) (lf 9060728872) (lf 1597573) (lf 1597573)) (node (lf 123156108116120) (lf 7527091331768779194412) (lf 123156108116120) (lf 123156108116120)) (node (lf 927853687049044106) (lf 8781623031379431981064) (lf 927853687049044106) (lf 927853687049044106)) (lf 131957436235982)) (node (node (lf 112710479093893) (lf 1117009265149542484) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550774955) (lf 9150666023434607001652) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 5903633724897170210836) (lf 14430134467) (lf 14430134467)) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 7822338305145354944536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 9150666041026793046100) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 7674638256163890004000) (lf 16711885013) (lf 16711885013)) (lf 3277113)) (node (node (lf 720660063086346376) (lf 918833285130780712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624729795) (lf 1103486372243030036) (lf 13624729795) (lf 13624729795)) (lf 1859779) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1026919677798285323) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 5903633720499123699724) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023669)) (node (node (lf 81605370723245044590002182) (lf 125351037190155) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 7305631311597431685142) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 9150593950447406153752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 991287) (lf 1080981566769725526) (lf 991287) (lf 991287)) (node (lf 15101304989) (lf 7231979452087373643814) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 1286173) (lf 1026920777309929512) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 1103496268653133856) (lf 13758931077) (lf 13758931077)) (lf 16040911047) (lf 819738704125280280))) (node (node (node (lf 319495) (lf 1008906381418037302) (lf 319495) (lf 319495)) (node (lf 1026919682631049378) (lf 9150422829054728552500) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16040730831) (lf 8191048000041778364428) (lf 16040730831) (lf 16040730831)) (lf 8523817079)) (node (node (lf 5436088337) (lf 1117024658043895920) (lf 5436088337) (lf 5436088337)) (node (lf 16107577516) (lf 8855473083357955145782) (lf 16107577516) (lf 16107577516)) (node (lf 135804653068439) (lf 7453367393773962166294) (lf 135804653068439) (lf 135804653068439)) (lf 3293463)) (node (node (lf 819738705199775878) (lf 8412526031313100505116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1117019159881777254) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 8191210149419573297200) (lf 123710025162959) (lf 123710025162959)) (lf 3408215)) (node (node (lf 88521223348365) (lf 1026937269984591912) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036163) (lf 1103496271069052996) (lf 14430036163) (lf 14430036163)) (lf 1974503) (lf 954848888546885643))) (node (node (node (lf 106507) (lf 1008908580441292858) (lf 106507) (lf 106507)) (node (lf 1035927981061849222) (lf 1008905279020679220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353743) (lf 7305703363693911605260) (lf 132506252353743) (lf 132506252353743)) (lf 206716307161176)) (node (node (lf 1812127763) (lf 83571339755544) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1117004865827717196) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 7969759136447480545306) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 2214797333) (lf 8412724189696705167388) (lf 2214797333) (lf 2214797333)) (node (lf 1564854) (lf 1103464381473275916) (lf 1564854) (lf 1564854)) (lf 123710025179297) (lf 3391845)) (node (node (lf 6375858207) (lf 1080987063388209192) (lf 6375858207) (lf 6375858207)) (node (lf 14564335813) (lf 7969714090555602108424) (lf 14564335813) (lf 14564335813)) (lf 925797) (lf 112159246352424))))))
set_option maxRecDepth 524288 in
private def p24804 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3822706c0631c1908f6339823c883f023420f40a9810e02a2187c65b061d364e0338d9284ef019c13b427b80ce09ea13cc06704f109f6033827c8547022c1514d998116366225bc659096d057e032815e82cb01940b2416780ca059a053c087014d029604380a482c701940b1416180ca05822d5c6570b5512f632c84bc8973196425c44b58cb212d225dc65909750c3632d830c8623196c188430b8cb60c2a6c4c0891b1106de04481b6837702240dd4db38cb636ca13fc06704fd3816032818b1c093a8e2cf80329d4301940c8815e87d701a41f54e5b850e036472d4e9f83ea3a7618d87048e931ca43a44dbb809636ea03dc04900f53a6e24184389d3303ec0b5814c9d2f02247464e9584620982749c3e709d13a4607682e48d8f1b1c14c473b9cf2088a2ebc4670bad1b2e02f873a817f1b2c05f4e8f81ea116c0654e8d81ea3a2e22e80ca92cb0dc44b24e898912163a03dc18d00f51b563c486d49d0f18942394e858e6e1ac2741c39308311bf637e80be9bef0b146fb4e8181ea39fa3a2c7a30e8939fe04580ca9c3303c4065473b862e09ca364c2db01951576347855c8d8b02fc70c814e80df02fc36286c90f421e54358873b00de001c1e94e7d80ce032a73dc0c505b939e62b584749cef12140654e75818a0b92739c0370129389e222805b1c4d39c602d83d49cdf02fc36287a10e9611ca736c08d019539ae07280ca9cd3016c003806e8d9f1b3c05f4e6780b605cc0a74e658bbe0b92731c6b50e9d1a9602d86a49cc31b1405f407580b601d272fc0bf0d8a1e8435880709cbb0fe4273426584ca09b272dc1790e091e3e3d2878f0c7926ce1b789b29cb318cc1724e5780b60a0c01d806c9beb37d403a4e5582e6035c14382bf0e09394e02d806e9ca3016c01e806e9c3f15c423a4e038c420b92382c05b1c3e1dcc382826b001e00147014e1f80b61ae436f8e1e8dfb1bf41384e4f8c660b82726c2a505b91c3e3b9870e9c97019426881608e831ca43a04e498c5a0b92723c0e705b9391602d80cf012201bc721c6b50d81390624b854b0a6538fe2a58b52852b020c14a4e3d8f561c8e3d287229c77039c15882dc9c2f021c07382b11c2d38e63d587698f4a1da2366c6cd017d376e3b1877d0f5d1d5e3d287568e43376c3904de1892a12b23d4c6670aa21a523d3c7a90f4e3782706c0eb1c1938de22f80ca8e1711ac2b246ab81c61aaa363c0bf0d8e1c2a384c7a10e111c063ca87008d6b1e5435a4e3580ba02fc70c81549c531ea4390458381e6160c11146bf8f461afa70bc04f0149384e3d1870a8dfb385c38046bd80be38a2049c1ed038602fc04986c50f421af2355c087008e0292354c741017e1aac36746a18dfa1c1435086a90d621cfc7094e338d9202fa352c0bf0d8a1b2435086a50d621cec709ce1300e138c61c78e2f817e0f543648e2d8f2a1cea715c7050ee61cfa714c22f04d9389e1c983d49c4b0e4c26383da9c4705e47084e2181fe385236dc05d01b20a440bc80bf0d8a1b2435086a50d621b6c70fc06d0006053270ec08d08b2032a70ace15017d386e3ca86da9c331b6c70bc7950d9138563658db702991c6635487189c27001c1ea46d78f421b5a708c06d1beb02fc6fa86b08dcf1e243734dff9bfe1bf2707c1f5029938360c8807a9c171e8437e4e0980c601ea39bc7a10e6d1b8e05f86e30d8f1e8c3634e0786260e020dcc08903713816081815e8dbb1b743c487029c0705340368e018dae37fe3d086b08da71e8c3694dfd845237ee1828041049537e6354870484cb1c1405f86a90d99097e12f801d04c906f604481bc9bef08bc13541bd821606f26fac7a10d8937ce033823104ed37c6033823104f137be32f86931b1b363433f4ded8696263a6f5c089037937a623385688d0b19641dd8541096908f632c850b0d0908ee11d823d0ca5379e10385769bcb0d6431d85329bc7056c19841cb835a072a6f0c65f0d291c6e3d2871a8f3704b43aec65b1bc11ab63bc86ad0f351abe3ae86af0f2e19fa3cdc79b0cfd3786177830c9bbf06941fe84e894330d0450c4ddd9b5e00ca6edc6af0e5537662bb84930ef21d642564dd78cd21a526eac12d1ba71954178830c9ba3196424c850d0a8604bc25b4dcf8cb20bc409a830c9b9b195434247918f2218f2377c6ef0eb31e743ac47678ece1ea43754dcb8ed61df43924dc98f521d9a6e3c7670f521e5a6e2c0f105b9370e3d4875c9b8319fc6dfc5750f361e743bc4235846a08cc1b44dbd89ba135408a4dbb80c603b403d44eb873e13aa10ec0c5043936e639e8db78f121b726dac5b90b86194a6d9c2f1061536c606380c9006536be11a82370ca536b633985629b5711ac0654da98212128a659c6470c9a139a652ccb9194a13146594309805e0e6c1ce81450612194a3b7c7a10edd369e0c58da5820605026d1c53d0881368606182208b0b048c127803289d70234230841e89cb13ac32484e48b0316142c0868c885f02341cc842e9b3f11742b2442f885e116420f4d9d84b6094c0194d9b8a8a1a326ccc23905451dfe3d2877e9b2f190c6cac53d0d19364e2e9827e9b23042408981e49b1f11ec24580ca9b1b1e5c6c5c7a90f4d362608981b69b0f126c24e80329b0b0bb41b6835684ff08e413f4d838a96125c2984d81867e0d2c4de84f7137135fe19f834b1381) (q (ReplayFast.packedGroup 6 0x21c04481c110fd071604487d910be06b41058cf68383070465481c518cd21fe43f8cf690fb1534299482f9a1634940e18c868f0700dc7298e430f051f76013815f0fba0234045882f025a0c3432785fa905f0cfc1a2882e8fbb009c0af888902ce021c04487dd1c0a07a43448f3710de20c619d881c8fbb009c0af888902ce021c04481e303ce04b43448f3710de0cd44234339804e057c0b38087011221f43ee8889194e381419c88851e6e1a240f3433990fa1f74013815f194e04b44188339109d329e013815f10fa1f74444884f010e02240f48689194e0c3419a8830994f192c6e6833f110922260438089031e064c0f147818f021eb243fcca7038e315a0e0c1c1038630ba43ec1bf109e009c0af816706f2031c0608f93110a19cc28c8dcd0d32088443f88890aca082c1b88d270a9a21f27c9c33f109d3e4611c82789f1f38040a64f8d80a202a27c5c15b093212d41f884e8847f08fc12086529f131da43bb85769f0f15fc2b34f8588a20e4c2d983da9f0716cc1ec4f81810a113c3bd4f7f8506089c1254f7d82620c427bdc56d0ab53de633286929eef0aac7bac23305453dce0178f591b0e05027b8c0eb009638223d3c7a70f2d3dbe1ef80329ecb01947b24f6d9cfe032c04483689ed710942118c309ddb3bb41e94f69987205ec6104f679c7214ca7b2c06909c93d8e07980e5186d1c4639487109ec3174c13d40919c8602427afc0fb01fe308a7aec1111bd51b1602e86c49eb7015c0194f598b3619e43294f57857a08a415382969eab042c0b34f5386be0a8a7a8c545014607aa7a7c319198d3d3624984f109591d6624987589e9715447a4c7a91e8f15dc7a2c7730f5d1d6627887a9095a1d643d64f4386e2375a7a0c12d06193cfe325830c91bb14ec25a48d9820a06ea468c3bb0979204e79f88d1102623742f488d89e7f204c2f388dc9e7b195479d448f81d2123a79dc6970d193ce632785aa9e6f19cc6e64f358a9a15da799c5510f520e142bb4f3185e20da229cc5550a713cbe178830c9e5b0bbc7904f2b8cf60cba794c3c109793a2634d8e889e4f126425b48138696204a792c51b09693c8e1e385aa9e4319ec0ad832e9e3f0a7c1b44f1d8d361a3278dc5930be93c661b7835a9e2f19ec0ad851709cd3c563bb85749e27153429a4f118cbe19fa46cc5ff11b104e609c84ba9e1f13f425684ab022e0eac0f58441040211b42bd4f0d8c7e1a32785c21701953c2609784b69e0f046c0e74f058a36161a781c29f0bed3c0614f83629dff020403f8efd8416073277dc4950a6d3be61af83809def017c39f8e2d1bf238cc005826c9cd7021c7354ef580a2029a742c3d51d0a01c2779c46709aa362410b85609b7303cc74547a180ba131c3d08db902a93bc632d865704c5034e2cc85f4812b034c213803f01293bbe01e83d51ddb3a147294eeb992e16cc6464047808e029a774c10b1d413b9e08581ba9dcb0c640a6458d8a4e16262c686890b113b8e0af816709a206a2770c10503a606ea751c0d5007e10ac04a45cf8b423a8a2e4c5c90b9e194a1d1c65b0d190e861d183a10ca53b7e3a083d28d8f020c16383550d8d3b7670982989db714f421c4ed9851237da72bc2271cae37fc1354ed785de0c2a07ec0fd1d693b5607a8e589da7119c1f54ed1851201d2767c6bb0ea611d2766c06501953b2e2b582209d930dfc17b83689d8f0c341314ec58c3e3b0e2cc85fa9d83142424c86849d7f15cc2384ebd871e0f4a75dc61b01953ae608181669d6f019471b4eb580820c1408f4eb380260f52758c46b0c3d3abe2c985fa9d5b0c6c70740159b6e0052318c6310d193aa63bd86cf0d621d047544eab9b5e0982754c071000e0f4a753c4c702a918563b886149d330e3c1ea4e8f8206057a741c31b1bee1b747074e738dae383a738c35306f10e760c0806c87370e741cd86529ccf01b47008e0e9cc303ac0cb80491c1139561358df90d7201c2722c16900e90cce0b0867b06590cae195864b066538ae71583d49c4b1ad4038426580be099237ec05f0df9024e06880928613015418446a180c21a822c2c1310b09387e06d84708f4b112470f47a3810a3a0a2aec4570ab91e862278e248f3b01fc722479581e208823c9c1ef1d311e460348e8e8f1b07bc733478b83de39523c4c4471ce11e0e03f8e7280e3016c038406d80b601b2039c05b00e509ae02f826a812b01fc04a429781060a5a0d8c081036106ce04081b287af01841eb43d580c20f52048c07f01211056042841487a701841e943db80c20f6a1ecc06107b109be02f826e84e7017c139426d80be09b2138c05f04e1055602e8154829f01740a7415180ba05420a9c05d02a5053602e814c882702142094417810a105a04bc07f012d0a6604182988833021420c407b80ca01ea3c0c79d0f211df63ce87808ec31e743b046ed8f4a1bb2351c7950d451dee3d08e608d3f1e8434f47438f421e0a399c7a10e851cc639987308e4f1ccc39346f38e661bca3b9c77d0ef51dae3be876a8ec71df43b1475b8efa1d6a378c77d0de11ca6394878c8ea71ca43a947718ee61e2a37dc7730df51d963c487708e6b1e243b2471f8f121c7a37ac7890de91bde3d187348d4f1e8c37b463d8f2618f200ac6a700291a8e35180148d3f1a7c00a4df780be37da707c0ff00ba383a752c0e3008e) (ReplayFast.packedGroup 6 0xbfc80cc4a10ca5405e0818330a02b269c1a58a8e9b8f197c6e35013869626a2808c02f036d371e6e3867e8eeb37243ba500f803e098a2c5c69b0b1540361a08a069fc33f840d34ffb9ff60d14805c33510d940261b78af09e931544278836f04163d223adc75b0f3e3c42803c4f10236082c2bec57d1e99149624085250b0d0f2e1e582590b5540161a589ac9ef318347bc50038682277a493c4f7124d40061df8440996f38f43494cad995a32dc2b88cb89fff179c34e4ffd89fa13c453d4ffb908a3fe619f882c9f5f036c7d746c783ee1b1a74fc2891d3d3fde06d8fd68d53114c3544e6981b639a274ec2891d393dee2248f7a9af314346bc47a183fa1e8272dc2bf1cb53fd60788222836707e40d94f97869a3e5a7bfc03b1efd3e0e22a8f829c9f03d47274ee583f63b9229cc4970a711e9606f87a49fab11343d1455d83fe15723cec0370f393c9629d8f2497db015c7ea4413888a104a3ecc7d917d9306e2a28c1a8f2701743c94ff385e20d8a5f8c5bb17e1144634c8510843b064c10e4ff18b661a827f7c46f0ae93fb628484b49fd717844094fe98a2e139260bc02d0036098a037c06f00020034776426f982e09ba7efc0d90d4137fe1c7803d05120c6c7ef86b10e6e382c1ea80bd04e10e7618d8179051203ec01c839d029a02e405682711bfe01b21cec03905121b7c6db8df90d6e09c4057839c9fcf13a47f2c65106613f8e17883649fc3059475c81a88d43305c3504fdf82f201ca7eec227050209aa7cec22f1f393f6e02981449fb314ec25b4b5f8cd6198c3338b5e812300dc0484de989aa37a27ebc57308e9038e11382cb04d5011e07180469fab0aac2d48fd3846609827e8c59d0065363632f8d8d0d21104e1c8842308250246067809100d93f3e0898dea9f9b060c06b806c9f97118c2b24fc98b3e10742fa4fc781e2086c11182e51e3b14fc78e4ca3846209ea5f8c6470c82193458cc23b04f122a65f88179194513d627a84f909f62c62354c08100c213040fc86a91d792266454889909ee2252454c4fd09e622a27d8c5b31f613f162a281ea9f87150425d457d8eae1ddc2bd45618afa15827e0c1ef01ba1b127dfc3131df12fb6032806917da13927dbc2af01493e2e32684ba9ddf18341b88f789d0b08bc13246bd858a1af272bc2831cad35e633d8f8a9a9f00441ed414f8e7a38b46db8e330012053a6a3c64d0c8e13a269dc65b1b35024e1618081012533ce00683da99db1b5c0a64c1d8cbe1a4260dc0a30881202e06181690446202a5fcc3050b4d1f1e3e38c1b183a2fe464fc52b06761eda60ec7c7181214ac7db4c1b8f8e030c010801702d2088c4058c1b1812147c0a14c1b867a0d243fb4c17802600147424c0f822e302e100819e97f314ac3df4beb88420f32405c06500c62faa3e3cbed0f8d1ffe24984aa8f8f1f1c0338063183a352c144880a8f8f1f1c236806900ca018c5fc880717da139440184f11002103c2f483bb102e11bc3ff4c098cea3ee25fcc0c300ce018c5f68c0b18120a445fc4c0b8186018c1448285181e17a41724bf98bd20b9469d4bf3871e3bba459c2d710cd22c6034806500c630745fc84c5182d22b61b88d428f8f1f1c034806700ca018c5f684e5115a30745fc8c09182e0c6c2628fbf10a922b603287c700d22fb427280c90186019c4588dcd0d2e17842f382e50c3e22b44598bf310220a241488d3a97e701a40338bf31a8e302c40f860d102d2fce03380650b66352c2628cc8916701a40328d7d1af2131467948ad916617fc45648b18f8e2fb4338806500d2139406480670bd2202c30f82891a96351c6648d4f098a22c445c860d1165202e2f485e7102e17fc4054bed819215925f5cc1b17da05fc0ba8bea97db019460d806317e605bc5f64c1b830606040bc8c9e8dbb09cc36e81548f8f1f1c06485150ace0194031840919da05e460d47c78a563f043df87c70f9e13bc1b88dd70f5e1dcc2ba4fc180ce01947dfc32b0cea3ef619882f706f93eee39887b09e73095c79c830a9f73019c03282ef06613ede7db834906861fc27dbc7bd06821eda608c2891821302e0348063050a0a246054fb59b861dd2778cef1057139a635b873d1cd20f4a74ec1791d391a86350826c9f67089c7d8c2cd04d93ebe2388e259c4a1d3a7d6c5990bf93eae2e38df09f5310d47d3c399083d3e960788221043615fc0d24fa3847609da0d9c52f03653e860fa80ff02a90e9e1d386529f3f030c060839900aa00ca7cec2c504e53e6e08784d902cd3e660fd81549f2f0d241a189ae9ecb143c2c38f651b1d3e5613a832c9f27019c13c802901951d9e3b381cc9d8b19ec3294ec38a3e1a12721c67b09c5332e344841b0879329e2a685308ddf028c15b44af83a21bbc2574c47811a022c7614889810e022c12b82b8910b336c18b8cca8fd7211c08d87ea884b10946268423188d1096212842719c121fe66c831b1a8521d628a8f36906314946e645118a223cda00ac0150f2518f631e875b09551fee2a2843c8fbb148425b47d98a76141c7934339806e01b20e2c7fb0fb21f7419c802702be059c1bc8831038921662db8652906320c4063808d0116146479b86971d8a17e20e2c02702be059c060886f0a323cdc34c8221038a21623fdc7fb0671217e28c8f368ff70db41b788748fb30cfc1a587fa8383))) (q (ReplayFast.packedGroup 6 0x38da88ec51d1fb1446e10585768f4f1e9c7884dd78a9a375a88cc087011a10fa88bc15d0661445671e90e4a227055c198511182b641543288f2aa21f192432581149ff741cc7fd4939927235741c48d24a21b19ec274510b86fa0cb2884c36f1225435e24e8dea968b01540a14931a0d224c45a24365806606d41b2508985ee429a5afc67b21112cee5af8b3a922324441a290d6a1cf096c8735051a0a22992883d05d1509441611890a69eb30bbc7ac510385ce0c32880c6190bed18de31b8694a03319dc80c50ff8112022c1b4503ba0760a8a87cc08d21f143f61b783589acb08346974d219aca3482454c8a9030205bc5fb50fb8216057a87cc399006543de1d2841ea1eb1944186509582c20cc2833c59320cd3b1632b8ec50cae439484a4a9d941e0d0454e50f384f2429a57bcaf706da2ba2762c2ef1d8923fe1a5834d11fd3a7e0bc8e9e86670ccc19550f186960cfc4e250e79b3a437c87350ef8cf238f43294397872e437a876c9c506da273a4d9c371136543ae53d90e9868227c281fc345207d439e093830ca1cb19ec80c50e3868a2622870c1270065437e17982f5006538f617c8e3ca0e7019c8235067a0e617da71ec2fb00652ca60ea81d903512c3e1a290669263154459448cd961e24c21adc36f0d2a38f41ad48c3919a230c2a588b8a07b228427888b8936340f44d850dd8cf6128417d8652a1b726ec2a689bca1b337ac0f4508181461fea6afc15b065532de0968310962b0dbc65b835a954f0dbc1b88aa6954b13f4552493987060e14690493786de0d5a48ec36d123924c65888555162924be49789370aaa24c249ac9390a9624d2691cd2307060e246934d239abe0e14691406f80c201ba488c9111f2e420286bcf97069623b286ad0d506760cf447e50d592320d244e150d3869a0cfc1a588eea1a3278c1a08a6e933b0dc41b78ab08b6b16d44ce833d11d9433e29f9034a19b041c0848652a197031411150c98426032a4d8c9b11545431e2a2843ea0e7176c2c985fb08ca179430f46c7845e1b1a823c0651fdb0df41954b3b8cc22cea317d0851fd9009632b8593053e17dc2fd84650c5e107c1d28399004a16ac12b90c70bce3fb67f690468c5f164c14f85fb011a17dc051854520e60f2c377841d057218bc12882e5018603c401981b503cd431e2c9829f0bee17ec2328657083e0e641d285ab04ae4214012c025053e0bdc7ac861f1eda18b404c82b6a10b0d1484250c5802e00940318069079a103a861c15f09d143060e99040a17f398420749119f2e244285ec5271d1142ee8058844a173199c6ed86909ecf199c2aa84971ece1a4285bc0c50ad142d634c85291b9942ce33a88318d3220c2858c60714391f7609787dc9fa319dc329859b8b363f4274dc3bb1d3541b68368032a15f0edc25d4ddb9bb6132a856c5091e4d42ae19f89baa1530cfc4db50a78cf6378a599c49f1eb119be28084f3126119a6334866f166542961a089faa147199c24b85551ece1a52850c5550a7238e47a1509f8a163c9a7a3cf470d2942762a28f3c9f773eec1c54b278a9a1544593492f8a9a154449745b586860cd41a088ee84d309a42da509b877641d273bc4771ced128e01884a2a1330e841f5509789ce13a42338564a12b127c6ce5093869626d2848c33d1379423e08781629f6b3ed42bb508d893e0f7c1d4508b85e23d02844c49f0ca5421e2a8901e94970ef421c45338bb6292a0f2c4950a6502a60f281e901ca02a243ec49510f9421619f834b1339420e17e8362a1030d0447e4a8788c6159a53ec06300ca069a538c06500c606921b3c367150e152c53e43678aa21534538436586ca0d9c045907e9acb15c46b2507f85fa0bfc019507d8112021c0f4507b83ca07a40728222a0f30d147f6c3350682270a78ac4991fd9360e2a58f151b05388602e8e20a0ef1a0c69850758a8604bc29084bca0e7195c6cd50718aa213dc6c6506f835614da6ecc4f11bb1379e2a88de6814b01340524b238a9a2c8a836c6790b3a194a835c04d01ce0292834c5550a9a2cc2833c34b1345419617b9059020a0da2596c5551659418e3278362a0c319dc329505f8caa0bdc33a86529b7f36fc788505d868227e282dc34b134940f61a2903c93630d2c4d8505985ee06dc1b450538a7a414a764c1b71d920d9a82bc5510d21408633c8330860f408418350558cf6056c273408f8882023c0e85053890e161a824c67707ce138a1d3c3a5074d029e02780a6a02b40541a290489dfb41144b147318de61cc4105836906c606ac1b58efd0716023c16882b6a0a30d044eb504f8696267a826c45908ca18d26ecc5511bb1412e17b8f58a0930d045005047935e0cec52c4ec9836e3b22822c34112b124ee10582051275410e1058d2ea0830dfc1b246ad8d5a15da591c55116453e261058f88827315041e481389e2b1da478a503f8696268281ec341142940ee0168deaa0730d045055037877a306a340c6810ca540d632a86990d1940be8178576a067127c019503182b63fa2817c201022e3d42349c66906e21a4a787c5450f321e7c3ab87731e1d40b66e58efaa057128401950298c9a191c271502786822842812c60d1bdd408e08581b6a04318ec256501f8cca1834348501d81ea0b926e3c341066a2702587c54d0aa22c3a653c495194e13f46e3501b8066) (q (ReplayFast.packedGroup 6 0x157c7b6837c928329ec32a86591626046c4bb49358abe3d9244fc15f005a09ea3f5c1170d16195432c865b20fa1fac44f48958c7e190c032806909d120de1a08a968fc3196432d88950fc2046c41b492f925e24d44a050bb8a12139a826c5990bed411e14f82a104c109a63368268a08737cc6d98378a07b43340194ffb85e60c2a7fcc541078e12d27f8d11500653f7e2358e18946f11ac23180d2931f263c16b8a369fb312647dec67b02b613a26e0c6630a9637026edc6671bb61a527acc4930cce1ea42a884f11bb53c2628e84bc9e0b16648804ed98a8612ea753c61901a53a86045911e9d1711547f84e878a8212f2715cc31185230cc22a8227071e38aa6a5c03b1a95397e01d8e52847f08fc1514d7788c63e9a6b2c5c104f1352e146806c9a33146c7ec4d118106020462a4cf1898a35ca65cc6990b1d3296750801b1c19326e11c8276981f042c0b041438092050a53ec461073e0faa518cef707aa0996006801304c9240e73a861e9203180c30948c388ae112c2ba48b988ae185a0b1c10302c522c60ad81a6915b04d418848a98a9615da452c44508e5228686f803302460c3244cc53b09121a6c7824853892613cc3ad84ac90930bbc416d10521e5202e09a852109711fa609d875c8f031e0434a47d58faa240c27e89008fb328e452184ff12111f56281850114611f3e32d8f588f8f1504220461ba09a186c2fa47c580ae43e2247c431091d1f0e15f8fde83c3078434647bf81c23a1a3dec1d9036d1ed602d8e5e84bb097479782a28ef30c6c76c476388a63af23afc4470d23131475e462381de018c74545b1889a0e4c1e94241854609042fa442983fa3a9a1cec5930bed0dd6061806500c614840d381a5025e088219bc0d900e104fe35b8e5280b3016400a806700ca0d1409f833f066220b209fc067067e20b417b90468203166478140598202005402c8845027e0cdc436413f80ce01947de832a820304fc00a810100ce019485d8ffb05ee0cc2080c52b020104fe2148806820303242b3880700ca018c08081a5027e0dd41ce84298f9a44d43e3439d89f222a21bac06500c6069440587c4827f019403181a5027e1f1428188a8827f019403181a500d2019c27b88a90f9e44d44588d771a9633c4652913b0739040609f81011172045c403806500c6008400b903d1142050c7a687570eee069c10088a50aed04060648567100e008400b813f028a050c080855111621f1c895806519e2019c6a5816900c6069c144831b03a6077c6888c9b019e00dc7334101906e22943e38100827f22943e3813f114a1f1c0648567100e030c0328063116210a42d887cd025e0dd22d8c4f902f233c2214c34511621f1c4038065108a13dc67884290faa04bc3de4429900e06fc6d0904286eb08840d3413f827e22da080c345116d005600a867300b322943e34015900e005402c84f7020204fe1a28836820304046d08807002a016428184fd09de008400b8a7d027e1f643e14101802a0164324810105d7201c28184f709de226478487c48203201c00a80590a0613f433d833f10a637443df4059908a201c00a84ef00ca018c02c8da1226622dc27c81a70f99016600a8649227213bc403912b09f23c243e64015a2623fe442487c70f6a201c32e805911c60054461889d092613243af87630ec21d5c3d787790ffe1a5434885770aea10a41b983750c46112c1078e6e802b3fe442491310fd2032425f85670f8e201c0618067002a040429087cd0446083468c4101a26221243e38ff9019212fc2b380150202019c03288e3108a201c031889d1972047608e836b065504767a58c0f0eb10406471806710da0dfc4564015a26221243e38ff911c6211440388c3113a402c24987b50cba0164189867911b60f442d985b10d2242e43d587af0eae1e3c3b98f4d02020bac2bb811d0029230e7fc884922621fa42908ff910921f1c42283430f991fa606484bf0ace1f1c47188070c92030c034806700ca44dc6bb8d4b19e2227446187af0ee6446c3f48f090f9a088c6b251319ff221243e3913890933fe44038849227219d43399131066a20da89cc845116e44ce33d900a90933fe440384bf2266201c2a8867510920cd44384ff9868a44fc4038ff90cf644e441b513f80ce01941a2833f105a0cac424836b0f4d3c262a18f08a27b06b472047dd8a861f72080c10101f612b22bdc0db0af51ef60bc87bca27716cc6c651398aa2212289bc49300d2019c03280631a9633c46bb88c30f561ebc3ab8773095615d41d5846d081d32e640391330192159c45b912b113a008400b87cd028614b408c8cb89187197434a8691063e16cc436867911b5229640388c30aa2153445251358f9e15443e24cd580d2019c0328cdb198a16cc66a513391c6154445b513190aa15444384cc986320c5c664512f828a069241dc06700ca193c3238330900f20ec403512d8f32418e3ab87fe981319e47dc48cb853e3fca42dcf03053e418a41dc34b06820cec465883b1812216a895c4bf1132227427888caa253174c13c51278eba098a292c53d0a4939a62238e689cb70c6c72d50c78146431a74dc5411d353dce33a90b49ddb00c47b94e1580ba38520a7c05d029d38ae2d98e2b1f611e360b98e691b6e1e3400880031dd944960258ddca24715d47a28694a2430bd4186511f81e6) (ReplayFast.packedGroup 6 0x6fc0288f6d006e036c011803b2276394c35d87530d661a9c369846d00d62c5c345863f0c8a195432c865b054a1884317828f03860eac4528441171604845be8145003a177c8a190f314fa0cc40c7840e8243195c32d8dfb060a003c4d4899f0241070e0df86550cb2196c5c482b116fa37ec1828119001e08b41158121135e124c33184f30c79014601b80db22760a942168782806f195432d8f970caa196c4888023048a0ae458b82db054a01440e38641006e1e743198bbf038606dc5da41c78332071c320c1bf0f3a00da0e3c6590cb6051400b80550d161a1c73f822108fe2e342c380cf0f06118c3204051962e0b6c15281c717462df43ce81bf0d7e01445cb46bf837e070c0db8b94838f008c12282b905b60a9435f81c69343131417546bf8cb60c14147847d0fe239fa0e3c6550cb2196c5c6879d037e071c5df8221060a046414789af1342149c2798be28c832f7c2138be0806f18cc5c64023806e008a028c489044100de1558640804701447518b85006e033c7b681691ca61aec3a982a50f3a06fc3c1802305b618842158bc707e22f242238ecb08e90136026814487331d343a2841480a30b445e240238046035c0678bb91c762e0a011c6bf0c66195c32c82a500462f345ef8e3b0556015c89d8b8d1de22fac3c140238d7e2c5c32c865b054a01441cc8023177a2e2489d879d037e071c7ed8ba08047195c32d805704c608c4011865905563bc41e68421162e0a9489d8b451fb61e0c5be80391ca61aec3a98a96968b195c32c8ef1079a108415281bf0f3a2e1c54b874f0d6a3b4254bc62108e6110c8a343998cb2196c5dc8bc7170a060c3ce81bf038e2e64158c0550289014635f86570cb20ac45e38051168a0e6454b4b458d7e0ac45e38051055a2f0c0418bb90306016c58b868b0cb2196c3108bcb088a4524729800300722e640a28b4503b206fc5d881ed217a3fdc37486cf03620b242978bd30e162f427fbc4451fed452622286bb1fef1d4c7fb8403179d1afe35f8ea3855a1906320862d0bed1afe1528633229200f41d5868b0c42110435f8b8d170a0aac89d8ef11ca61aec3a987a517223a8c23588a5083e2e2a452c42311493a8e32085f68d7f2c5c152803d0d7e2f3475186c10d6a060c72946bf807a196432d913b1ca61e7435981bf038e1afc7ed8ea31745452601e86550cb62ee45df8e3b17063a8c36086b51f2e394a8a3c6570cb60b6c3648e7f228b021c88282b8a25736dc35b80729cc7036c23a8e631ca52c5e32d802d0caa3db42ef8279228e44fa124c6550cb2196c1248b1709e213dc5374b178492195432d9145162d092632b865522562c5c2798b5104922802895c6570caa196427884f7225544fe31f86450caa196c89f514782ae18ba8a2c4f3151d450e7c88df105713bc6018801f1de144ee32a913aa283065489fc3310c5d44ee32d8f9699931b140a7801107a521fe664887e91cb254c4724aed86de0dc45544953841a08144a948e591ee082c4724ac795da0db456350618932418289cc53f042a42f283ec13b0a8641f23fac3450fe944de0608220a26b124c27984aca267377c407511f8a820f1c88c5105803200a413151018cfa2442874c161065d4326043808b057141566e585369f5b02340458fac9ffb17fc6ef88d4909f021c04582b6908f0dbc1b8884e903b20741a088469f17023404585fa9e6343fc1be421183860842791c08b01123cc2468c51f11a1378e2a083c71f163c8a6efc08b011a3aba5edc59704a23c8a4d1cdb31e5e014c82349779f222fc42fb425f89ee440208cc977068a25dc1828f6d05d619541a0811913462f3a08ccbdb023225dc1a087eb022e1a2c08d8ddf04be07aa6efc65512b1097e32b865b04bd2f6e4bb83411eda0464175865517b6268e28b89f092ef3db408c86550cb6268c4bb8a7a97b72f6c1c48bc092ef045c32a865b0c5e056c28b81a292830ab4355425f8562097a44ac4650c3d046608c8f6d022e22547b681170426086428b90548fd7195432c865b21a104666ef87eb12ee190434386550cb2196c5898a7b128222dc08c89331bc6186c8644de38caa377c32b8b350bfe2cf26efc34513473db408b86550cb60d2c31789a302b6145c31f86431bbd267e1d6899e92ef19544bb8de31e430d148744de38caa196c5878a7a92ef03c408b86550cb6244444ac5170c7e195432d89110c8a18bc6f180671e4225dc7fe42eb822e13bc7b69101223e0bac44a8ffd9ffa415632a865b0c5e08840ad80eb03493ff6345863f0caa196c321907d042618bc0ad905509d2119c0654895a23e19543f0c65b220a3ff480a84fd21d10bae88f84ef0caa190c44a87e105d622da7fec6550cb2196c7fe8a66a2630f8c2744bc5979a18cc5e2511fa2023db410c84ef0c8a195432d911f0c5e25dc790512b963609244f1511fa2023db410a865b161e250288ac6550cb618ba880cf6d09de045c88081a89ffb3ff453951019eda13bc08b86550cb6068c880910502b618ba882c6550cb2196c4ed8b13068e299a880c4a908164414277868b0d0e163c32a865b220144162038bbca203101c5ef90cd8ae6405258bc6570cb2196c58b89dd049229a27b6c6550cb624427b2c5ff153d24d63458687126a032a54bc435079910de21b8ef49283195432d894092ef1914321889520aa)))) (q (q (ReplayFast.packedGroup 6 0x101c61886d508aa018c0258c27081a30e42058ebd186e1ce4716862501c2384c3a7847308ea03f42b68c3b08c61c4673f8f5718551be6353819116fa1be47e38c2c8df330f422a86d501d606442038c31071e0f4c716874f0c4a038439d46d5897e1be436a8c208df3131436946d581d606440b0801b1c111b4e2068c388b0f036c038440588aa1e2471383d9080a30d42a9858718751b4616482970e22184a35fc1751c1d1ace0418e848d5f0a1c5f2869f0d4f102c61b469f850a189407082cd0b66115434f87170f0a240416c469f8b661154716870107aa004c7d8468b81c20b341438e8a8d0f11342238c35186e02343114645857e017c36686418ee2184a31ece5b184118ce03a8be48b7b059c7cd810d0b91085e21085bd185e07dc0fd8c231842408c10b8fca8b7b02b405c8eb106fa18842f8835308e630ac76e874c8b0f111c2c387850e8638b43a583d50f7e0e3c2108d771861161e1618625088e184a202c393186a0e3c6188007001a0b0c31280e1088e01843678e6f0ea61ca421086130b5a16cc61484051aee30ea202c0e10c4a11d4161856d187210145f28df10f6a0a3461344db8712309201bc74b01be36ec0ca8c39006e188474844d58896036c14886251d9e01d223fc5bd10b107ae04c81ea88fb0c2c3ae8053028110b624c90ba884f2bd41b68ae288472b741b68af2860b0dc41b78aaa85d70dc41b78aac855b135426d823a84bf2474125424d998215b4661424ba212246a122c99d15ed070e4ce836f15da0dc4552419b949e291427e8a3a832f1f543ec414389c2194a08fc67b09cd04662a2843881fb03ec65a8427186d03ee21584231869014616087b4809b036c71288a4808305cc0a940238046014488a83130c7e1914020824506622dac0329147088611f43168b7b059a0134233846316e22dcc2d9839307aa1cfc6fc8fdd1f3a2da41558b6c809b2dd45bb868b0d0e195432d858716f215b480a404180a2008c7b68169009a2d9c88a863f0c8a06640c98b630662019c8a3811907f22dc40208b690bbe37c2020cb63060a01045b280fb00ba131c5bc8fa508c606fc5b985df023e02141c982790da2089434f40518caa196c3178143009a195432d8911081a01440c880fd172e070c5e04051881a0ff432d86551222050c31f86450c86068c19884e90496065c03191470626050c16d847d080e177c8a180510335065e5e78ba9179226845cc40518cb61954488821500a22e940cb8bac83371a2c34380470442414c2318438832f03ec18280410cb619544888169037e075410a811f00a21b447398bb68287018c0268b170d1618fc32286550cb2196c3218143032e06340cd90bd178218bc198824b1772014427483e3228d092e0258202809b0134122cea30457177c8a141c788d2071a101c6570cb608c413141c7a252174c01883ea809b0804026802316d6071c5ea863f0c8a195432d82db0c5e0cc403d80fd1736070e0e19014838f18fc32286550cb64504488404d8402008c34582db227e01940268f6d228e071c85e8443018e017c32a865b0c42405423e8b7501be15c45bc84631b56100c5b98b7b16de021421182cd040639ba0e3c0650046451c10086550cb62ddc07e847d219a2dd2026d13f00ca080432a865b05b601ec02680fd038e2e9480a8573228e11f45d141c7840244fc02680fd028e18fc32286550cb618bc80a832d06d6046432a86590cb608ac0e3903e845b1abc265422b8caa196c3f581c79eb226c20e1c6550cb2196c175825f024313c486840fd80ca1a2c343858f08fe451a026c6550cb606544884037888e3f5a011cf6d0cb6196458b80370242013415680870046195416d82a502d218bc14781c303263b340ad81c7037e075410a805117b22e945db82291bf603f436a86f8838f110c147803b0d161a1c110856b08fe161c233822b1dea10840398faf0d661a9c0e3422b80d6103a0e1c65b0caa18bc32c804d0c7e1914197833103863b241be41c38cb619543178313051e05a401d81d50bbe09e403982250d621acc36b86a71bf62e4c7078b94809b077c026412182421a2c85e8f6c824300dc1568023007601ac58b86550cb2196c16d82a50c422444147901502d2070c026822d033e01948a3844308fa01cc35986bb0da61a9c3a981c701b611cc2108ef504162e5c0908bbc8387196c32a862f062624440b48023051e00dc156803b00d60a940df80a3038608ac0cf81d9048a08a41258baf174e44ac707424b851e00ec32a8fcd0d661a9c126824b068a092630289d6848b2ecc5d58bbb01ae399a115c169051e00ec0c780730d621acc70586d30d4e08ac5ce8dfb001e3ad2115c313051e08a46fb8dfb17362e5c1928385173d071e5eb8dfd1745070e32d86551222008c3178037055a01ac3228b29034e0da40ad805117820e141be8bdc80a3195412487e0806f008c01d82450d161a1c32a865b05b60ae401b846d01b644ec72986b10dae01447b681c3051e08ac5c7822d038e2e0c2c790cc838f3db410a81c6845b195432d894b068a25620e3c65b0caa18bc1898f6d049204645be818b04422dfc0e981c68457036c01d8e530d761d4c35986d30cb6145c293805904562e0c0cc819316fa2dfc07d8eb48457036c31087a5172239fc2218463080611cc5c584231711071e7078b808387) (q (ReplayFast.packedGroup 6 0x9e46158225052f0b2414b42e196ce16b45b98be516ee30a46f88f911f2609e41708c27185611ac11282a5007630f416482970e1a1ad4147807096ef16b42d98b759d6230f25b9c0eb184a162c3a68c3508c612ba0a7c14f07a52dc60a381a296df39446184b6d82ee30e25b5c0750d621b5c7564b699ca22d925b3c0db01be2ca25b2c3f118612d8e14486a0968b0aac72740dd81ba0364594cc2501d62f9258bc5c704f12bde0bc8be495eb05d4612476382ee1b4a2adc4c10ec6156c39ec7650e792b8e5718c2495e70aac1704ae3870e30b2556c27506fd2aae23483ea954b0b2461e82bd185a170448d4a978ea61b82522c0eb147730941cac32507291d7e1478c268df303c476646d5864a1be2351c60b0c47171c4bb4045808a0e3c06f844700c21d3c3a98e2d0ebe3af41ea8c21097e16b47c88c2b010608a416486a30d9e03e44d08166851703ac26d4153880e30c41c783130d0e03b40758c250b1605d40f780630e9a30d41ea873d1b6e054c2638e9105ba30ec23186c883230e4c1ea40fb86323082075c0eb07fa30cc07d8c3d0322392461641918d0e101c618828b1852089c36a8ebd0c461cfc6108df9194a06441898f711fba309a36ec3871849003e0fd805d063e002c7198e350e02003c139400b8012002c36e49a183de07c44cfcc21064a30ba4a5c229058a0a0c13645bd81da2f9401d80f5186e03345be80bd088a111c224844b186a30cc61d8c3d09ba29f42de85d306260a3c72a8c28923703b45f280f1184a03d461b80cd123630a44a5891d04f1252e06680ed17ca03c4612891b1852267c619894b04f1267e0788c2501da2f940b981ef0106016c07a8c37019a03143c684c71cbe12fc61d86b10d761dec3a982c9187a3ac4310899d9cf2159a4a5c0cd01da2f940788c25006205cc0f7805b018a0fac25f8e5f0d621ad436b87e102a630bc189837e923b2df42228447089230d46198c3b055a29f248dc1ef058a3a72480c16902e6057c6104295857a0a5238bc4bf098e1c5a028c1fd03f207cc6108c23184a3ba40288be48b972df401681110b96194c872867704f5172e01685cb04f121662068be48fd71cdc36b876f06260c94610817902a51dbe6c9827f18661cd62d683d88d7f0c4c1928fa11841184674e8c288b17023461a840b186e155e1fe874d186514162d6862d0c3d12be03180ed019510ce18983250d7e30821cac385185d0dce61d8373098230e40c98c2503e6382c1f9831302d2016c0668385185e0c94614828900ea1aec3a983950ef6002c1354395819a0314061889f186e15c43d2860108e10dce61d83f306e630ec3b7873702d20334062856b043230940f9855b07a60f6403785b1071a0e3c2d68611186a107c6188c3d085e10cc2c5861e86e7056c1f98737072a30940f9806b03521dbc0b480cd07a60f640378007071e394c61886bb0ea60dcc1ff8c3686e713bc0f985710f4a155c2ad852b20d20dcc812439582d208047b182130432064c61c856d098225d47348ebd07a61cd41ca84af0a091f8604182c71c650fce032844307e621643f587e118651fae0ad87eb0ac30fd461b43f387ee2f9405880bd02b605a418983f3186e111c222844b186630d461e83ef14fa30c42d685d31ca230a435882891c1609c21f9c44302b60fcc61984530ac230ea452c3f51865227e15f82c5185a3a0461547d588be15821fbc7d5186e0fdc3438c328fab019422287d5186921660ad885900f206a242ccf630fd7111c222844b186630d461e85bf14f91f8622687d99cda30d23eac08d0892112c61d8c3d00f236aa3dfc1931c951e761cd8f5a8f0b019c5be8d4b00da309c01a8231007a00cc1cd8c308f0730e40ca8e4a8e9b101c7b586d301be0e4c22283991d7d1cee0b08c208e7337dc615872986be0df2113c2bd057e0b0c6158c29187a038611c8d6480a3018461680e1051a00ec03886b10e6e382c0288c29057e089c345826b187a0c4c2358465187630d47c085b103fa07e425f8c211eaa308a028cc2d01c20a3401d80710d761d4c35c87190d621cdc22187290b5a0a9c61e846b08ca30ec61a80850b6212fc26384c1184230e40c9889f181e0c946118c2f03ee0142153cc2d051a038416186251f220b641538c2a8e53110c0708e27186a119461e8625080b101423a471782ce3082381cc25071230b2343c4530d0e30ea37cc383185d188e1458c29081a101c61c8c31057e05f4142831b081630dc3af873d0e7e36dc6fc8151001e09aa145c2d101f630f40758063079e17047c882791be21034615801d0052309c1598c391c1a0a9c610828b098a26446d584e481f71b5430586f918421ca4616871702d21c0c61482c308aa03ac2038c311d7a1ce439e8e2d1c2636dc3a780fb06260c6464d8c2f185637cc13b8c27044a0a561538e71052903ee031815102a63d7c0fe80891876188c0658c3708c603ec3df47038586115435785b3063609c438187071b6e1d046a781508e531b5422a840718623af439e873f1c5a36dc6fc874f0e5205a439d8c29059a16cc18d8273001e054239dc40718621cec189831904fa30bc2f090430c5d1cee0758fa102a6308c05681fd011239f461d846308ba3a4461a8c370c422292394c40701d636ec7048c27003a1ca473282788e530f3c61482811c551c5e0758e0901d6) (ReplayFast.packedGroup 6 0x2bc3668e330d9e37e43b88e2d0e92087461e835508c230cc2d9841300263ec43578c2d1c06184a209c44307a90d560858c23010202bc22183831852017c3678749043a30d461e8443010202bc02f86cf0e9238cc71683550a5e30ec2338c330b6606421aac44308320e4c1c88b6518650876221846908d611946198c3b06aa30d20d8c3831852017c0858c23010202bc0fb81b104120874221846908d611943678c33187630d43a483558a5e1e8a10ec1b1021e04345be847f005e06c410e82090216308c1c18c29021a043c01380210196050c02f8b7d06aa194c2f7841286ab137c2b4421d836208240858c23010202bc0fb83831852017c017810d021e009c01080cb02861b3c3a4821d0dce03e45be8c3b082e30d429781b306aa30ac2f7865308320e4c61984e11555105e611805f0be2104e3638c2a82872df42098c3b08a6113c6198c35155617b40a1441396fa104c6198447186e105c2268c34882f187c24685ed0ca6137c2b3441389ba2aaa10ec1b10412042c61181f7070630a402f8081021e04340578b7d017e087461d8413088e11146198c3509ba172453e44138362042c61181f7010202bc1c18c2900be082405f80270042110c065821d187630dc7b18e8d15c5087622484530ac230ca104c021004e03345b380cb08be30da0d8c10b184607dc1c18c29015e03e40108027187a104c0668b67019630dc22d845d08b230cc61d8c350b661a3c2978417098230e40d88787117106c65b38c3708ba30ec22c8c350a5e02c43738765036215640df856b0412087461244179f0a1cf42ae4413987a042c61181f7070630a402f8081015e105c22b86cd017e38cc6fc87651c5a104c25f85cd186616cc1ed80130d95173625f810b184607dc010802709ba134c61d8c390d1e15747bd852f186e30d473b84ea8827042c6118081015e07dc1c18c2900be115c36787490d9a1dc42e68c3b0baa16cc6198a7d07ea30d41f88c370a5e104c61845d58d1e02bc45c45cd870630a402f810b1846020405781f708ae38cc71686cd1bf200bc7698c330b660c5c139ceb304e5115e086810b08ae11542288c3b186630d46de8a7c882f30f41c18c2900be042c0108027082e19dc2e6844308ae112c61d8c371b1e159a2e6c5ad187a308c0fb8081015e1b343b886170d1e30ec51b8568882f043c0868b7d0b32194a1c1cb7d082e055c1928c2f07060e146168fc71849172e2e685d50ca5105e0168276815f02bc3748c3c82a700b413c40af882e00b413b82c918560b0c61682cf185e172c6198417017a02e405780f9005a0c4c1928c2104f216b43518be50816054c61b46a382f22fcc0a68c311b6e2fb435b8e5f184d172e20b8b7d0b9630d45c086a318792e06017802d1ec2174c2f682fb17091a8e35184168b97105c2088b8105f62e1c61783250b962fc42fa45cb805e174c55584a10b9604525c3c2fb082e00bc5be82cf058e30f461585d30bde2e168728aaa9703105c016889f8b8e09ea374c417005a3592372c5691875105e61482c518560b2c6178b8506be00bc0138021003641fc5c082cd187a00b45be85ef082e30ec2b484a12036137c08a441798520b1461582cd187a17c461a82cb185e2e141af8c2306a60afc6168027170212bc5f280211c32309444f8c37017a03e429781b30dca1ba435a87490832105c00383931ed630cc1f78b7918712e1661482cb17070df46174b8198520b2c617837d059a30f42328c3508d230cc1c9846b18760b1461582cb185e02f407c835306be308c29781b30dd21d2420c489f859a30f422f889e96ff15b42248b670ea61aa42384b7797ca15b42248b6707e230c472886bb0ea61aa470f479180d215b45b381fd03f207cc6108c23184a022408581891ca21aec3a98b7b073e118470c8c2d0f220f9c230803d0ada112473186210c4a187c61e479187d605842df816909aa30f23a5c05b0ada11245b3877b0e96387c5bd86a9884213aa1ccc44b08da30d407e8b7b07220e620e3c44b08aa114461b8c33186a02343c840e183f61ad402e8b670fc230ac35880090ef60b2c0708c2880830e140788c24802307ec02e8b6702e616dc30786b10d6a1cdc36b8041029a12fc00480110ab630f40e38c33088e1e243f085ad1f2230aa307cb671ca516de0fd805d16ce000400380030076053461386e11c3637c43a085ad0f1230cc2e98c3d0ab7112c1678e32866f0a1c19b40458ae207cc61984470b6e16b42d98c29081a37c461c8c270ab6011430687a48b6f15c40f982010a9230cc1c7844716ce11b41ea8e2d0e9e1e942068c390b1213042ad860f0d1e2ddc3548c2f010622ac6118c2b09ca0d7c0de42e1811a118c257808d08c60b8461e85b7184a30cc6188be516fe16b42d9897718512dfe2238b6703062fca2dbcc33088e2d9c07580f117ca39f461485b3059a2d8a170c463186630c423684af17ca103c31685b7184a03c437c8e7d05c230846ff8c288b6f18b423184af17ca111c5b38b7d1d6216b45f9816902e6308403284d11c96059400d802f021e16dc8774b7b96ce11b461a80fd088a11c25bcc0d7030a394a5a2c0eb17ca30a41448c290b5a03ac5f2845503122de47d986bd184e2d146154b798e0e382c3a086b107aa001c03945838326160a5bbcb6700c203ac2038c25186207cc7184b739f22))) (q (q (ReplayFast.packedGroup 6 0x43e08782658b5a09e2104cc2f015a30cc07c805f184203ec21486e10e82002c61481fd098e02fc6118111015e00b471a800d07b616b41a9827b187a3cac34788ba836716b4679400b836602b46198209187a16cc02f8c2103fa131c05780f9021e002c71a420984ca30b402f8c2103fa02b461984c7017e308c05780f904120d4c3628e3504e205a4189831f184a30bc0788379036a086a138c20900be30840fe80ad1866131c05780f906a9099602f8c2103fa02b461984c7015e03e406e826517ca03ac6128271187a0d4c1aac1750d890d4e041808518560cde2f88c3484e3037402f8c2103fa02b461984c7015e16cc357815284cb037402f8c21015e07f474e41539dee09941ed40bf84e2054c61e80bf1852017c61081f5015e009c1048337095e3a745f2433782a630f402f8c2103ea02040568c3300ba02bc221846508d61b3c61a8c3b0e820e4c26383d284e3017c61080bf18520c6c61680bf185202b4619805f1842008401382710886111c34380cb1ec62f943c58c2484e330b406e8153187a017c61081f5010202b461980af01f200840138e35097e131c2628c3b187211ac6d587d51f0e103407b4153815a30cc05f8c290b66017c61081530636043a0a9c05f184202fc614831b015a30cc22a805f184207d4057808100ba1b3c3a086cd1bf202fc61485b304e5043e0568c3300be308407c8021004e03345b380cb186e117422c8c3b0f4230d205fc153035602b4619805f0042009c0168271017e30b413b831305f60454250810f0886114c06590b71875043e02f8c2103ea020405780f91c2a1b6c0ba8b28817f00b413b808100be30840fa80af021e09c402e80ad18663b5461b8447017e36dc07c83130d7e10cc70a8429098a30940b48c3b187203c4194c57f044509c62d680ad1866017c61080f90042009c01680cd16ce032c61b845d08b209dc61d8c3506261e82087c05f0356443c016827705f60cba056c10f015a171c61441b380be0c6c61040ad80be308418d80ac83630a2461441518c4218945ba4143807a2d9c02684730d5230d2087c0ad0626017c610802d04f60c6c61440ad80be308405780f9015a110c233846108b630ec61a8c3703fa02145b38e350986042e1fc8c38815b017c0568db70d6e0ff45f281511852042c616814301ba2da2085c02d021e071c085415187fa2f940568db70d6e1b7c6fc80af027e054461680b1021d054602f83f907e23da45b7410d821a01c209fc287066e0436002826a815b017c610813f015a02ec0fe81ef03ea043c61d8c25184630b4075811102262f940868c29050e05440d8856082a3017c61080f9097e133c7b481508363043c61680af005e2df41f585ad0b9209c461e87070c4a1d4c4ce413f80be308407c814d027e2bda0a1c3f91ed104fe07583fb16da3092087c05f184202bc07c8021004e032c25780cd01e22f94612817303de053470a8db7000204fa086c0270042032c02f8c21005a2df40fe81ef03ea30ec6128c231de604442e58278821744a461e40fb80be03ea06bc3fd1865017e0858c23021e04340178b7d01ae06cc619805f03f230ec26e8db507d5017e013802101ae032c02f8c251ec6050c61e86f9185a189422580cd070630a40858c23010206c4322405f836630cc0a18c3d00be112c2b0405f8216308c0f681b1028630f4013802101ae032c06683831852017c04080af0d9a1dc41948616836306cc61981b1186a042c6118081021a02bc2d68a7d09a636f41f883f507fa30e461d8c31186e1d2c5f243298216308c0f68081015e009c01080d7019603341c18c2900be1b3c3a981b3186606c461a8143187a043419485ad0c1a29f46de83f518761e9461b4329870630a405780270042035c06580cd036630cc0d88c3506aa043c086802f16fa1acc61585f30ca613842e183ea8367050c61e8355004e008406b80cb019a0e0c614810b184602bc2d98455036630940f68a30836703340758e8b17c906c60a18c3d08a2009c01080d7019603340d88c2f070630a402f810b1846020408680af01f20ca4619841302ba36f41c08c3b06a607e437181b288270ca46198143187a11441aa80270042035c06580cd036230bc1c18c290216308c05780f9005e0fac2d684170dc90ca60a18c3d070630a42d9845682870d54013802101ae032c06681b1185e0e0c614805f0216308c040810f021a02bc0178b7d08f630d423f83290286194c2f7837f18560c4c0ae822f1bee1bfc3808e130e8a38cc14c81af08250ca60d88329185d11fe5be810d021e06c4617847b186a16b42e48457186511ee2f683290ca5115e1aa80270042035c06580cd070630a40858c23015e113451881ed184a03ac3508be4882f017c04081f90dfa02fc18986e707020d4c0d944138b321064555839318650d561c18c2906aa30cc1fe821c86ab009c06b838318520d5461e86af185a12bc10e4355821a043c06b8b7d070630a423f861f0c5a0a14616432986520dfa10ec28917c9035e10e83831852042c6118b67041230dc61e845b08ba11646198c3b186a16cc297835517ca036406b8c2d184a160c61c84c1168a2c940ac847b1fe90d565b386a6843b110c1c18c290216308c057821d03f207b461d8c2508d6119c0758c3d18662f942d98b62843b110c06283831852017c0858c230102) (ReplayFast.packedGroup 6 0x3a2a06bc00d043900de01b8c291c9230f42d980d7186503f64808c2481d715b4767858681af00dc6148e49187a0b341fa83f907e230dc61880d700d230e47368c3708962d9c0068be5186a03f41cc83910ad615cc20a8c250e8e088c35a81691ca1035e2338461187630d404283f118620fe461c800d17ca1e443a540458df61ae201bc5ad1f26450c73d400d81ae01146168227006e30842058c3701d630945b386d3088e07bc0bb84c5029e0034664414f82ee053a022c0eb184a162c0ca8045187906562058c3701d630941fe819518661d3461a4045880e30c42058c3701d630941fe8c33008a1d3461d82e1186900de3538037051630b42038379038e30ec26e82e086f303ac61285571869071e1458c2d01d630942c58195187a0ff42038c3101d60114612419588ca12ba01bc0eb184a002c0b3816107ee065461c83fd081630cc61b81c7051630b42038a45186230a41c783791876162426089e907a60a0439b8037184d0de62058c3701d60ff46198c250e9a30d41458c2d080e0b820e3c0eb184a002c2b885730f0630ea0a7c1ef098a053a086c4471d3103ee6198c29057e01845b3844300161a7c61e846508d630d461d8085072603ec366877b1c6637e43588e2d07a61c5c260831306f230e207dc00b03e607f46128c2101d603ec5f285b10e7e1d046fc86bb00ea04340b481c680a30b4461e8465186a11ac61d808500c22d9c22182310472309c61582bd00a21b343878f5680a301441c1c1fd03fe267a1c0c38108d2188a1c0c2dd1f250ab62338b7d07020fac1568278870300c413c4355851e309c2e08df085bb03c4612818305ba09f21a9cee318750b766f88c27007603c461280f5186e016c06689a1051e01b435a82791f22247461587e11236267a163c225052a30aa139c03b019a2de40388c25051a03c46164217801612fc2628c21064a059a104c287057e037400586b50e0201d409f81691ed2071e189815e82a330c401e828702a2013461a81438d761d4c1438a7d07e230c45bf8c3b09ba30840a88e5b0176050a0c8c5930b5502b601d82c301ba3a2c0388c290d62019c384871080e739fc615405f80be30b406e845f08160fd4204840117ca30cc61c8c310522062403a838f0d621c2439b8e0b032203cc0e38c29015a30ac0458ea11d9a01cc61080bb0d2102b6079845f001637dc3bc83131842059c76684bf015a0f4a0e3c0670b8239fc6f88c2b1eae309a0c8c05f0e0505260c4807480e7018c032863d17c9017e0a485bf18661704614840b17ca16b42048401187230c401e838f03120a246ff807318421ac4032873700be02b41ea414988be18ac30f40fb801612fc2608161032630e207cc05b04fe328c6158c2701060b1c01d8e10816309dc1928c2102f22c5c61982790b5a170461e81c717e62d9c76a8c36815f182c0588c2b015e188c61940b188a202c47c840bf85763d4a058c7370b5a171c0c88c32815f0dac1c980610e861ccc39b870908a202147ea80af01ba3d5c3bd8c271be237cc2d683250c2e0f6c61081f5214502be22883930e6e30b405785ad07a902be3848df104fa2dcc6138325054a308448d82dc80bf03d471b405d97ca02c405d80bd00be0174056c08d186a1134452405f80ce184202ecd8f0e15002e01780ad1866002c2218453089a111c61d8c35186e107c2408fca801702fc611805f184202bc07c8021004e002c61d8273070230f41a9846b0196017461b8f631d2e03bc6128c2d17ca05cc7e0405d801630ec1c08c3d06a603ec139805f184202bc07c805d184a07bc1aa405d87060e0461e8353001630ec07d8273041230a40568c3300be308402e80af0042009c0758fdf17ca30b475482170e7e1d046fc86bb027e052403a4217815a30cc1048c29004e00841c08c3d001630ec7ef8c2d070603ac5f287c30b5a017c61080af00ba09cc07d83531d5211ac065802f0b620f4c61a8013042e107a1c1c381187a0824614800b187600840138383184a03ac7ef8be5050e30b21c1c381187a0d4c0058c3b01f609cc0568c3300be308405780f903de1e34362876317c90e060058c3b01f609cc05f8c23015a30cc02f8c21015e03e400d8021004e0e046168e97186e0e0c61281ef0f1a2f9425780ed08c6382461a8169010a1b121c1c381185a09cc1048c29015e02b461985b301e20b947c186210c821cfa1c0c0ad1866082461485b3001630ec07d827300be30840578021004e1abc0a981ef184a03ac6dc8be50d1630da139c00b187603ec0568c3300be30842628c39097e0824614800b187602bc13981ef184a03ac0878be5187a0a24745427380be30841048c29063602b4619805f1842131461c84bf001630ec05780f904e630f41a9810f15ea38521bcc10d10b109ce1048c29015a30cc02f8c2100ba02bc2d983791c6638b4380827286f3002c61d8021004e021461a8463216e032a194c16906523da2138c17900e9082605f8c23022600bc00d8021004e00b45be827704f216ec877410f88d63e1a07dc021004e03345b380cb08ba30da005c02d001630a407d831304ed03ee0058c2901f6017c61081fd015a30cc26380bf1846044c08880af01f200b45be84290dc21d040878e35010602140068c2b186a0f6c2d6827b0be60c9c329410f805a043a07dc00b185200b461780fb0412)) (q (ReplayFast.packedGroup 6 0x345f282871c1630dc22383d3002609ac189831706fe30ba003c00d17ca30b401e8c29050e0014066800b000e39140af4007801a2f94616803d18520a1c01b84bf000a03341898007187613440a44007857e00345f28287000a114c02681f3184a3d8c2c3813f000e3b7c383404d800a03340068be500b6054c02f8c371d5200042c3403d985a002c01e86d502bd00f601b8b7d02b600f461984d909c208ec44f403d806e056c0b48c2d000a03340068be5007a1ac46a580419be6309a01ec737006e056c0b48c2d097e00f461d845300820b0c15e8c3d0ede30aa020c00d17ca30b41488709008230bc02685ad1be209fc13d82c7184d0136229873707b101062298737000a03340068be500b607fc3bd81b301f100f601b84bf000a00340058b7d09ae137c771823b1ec609ec2238734806f002c0b3803d185a00dc36a8c28806f00f461680371866002c0b3816102d2001406680c5001a2f94143804100be03dc10c80750d62159c1b94041807a30b415f800d17ca0a1c01b8c330016059c0b083f3000a0334350403d806e30cc005816702c20fcc0b48313000a03340068be5007a30bc1928c29051201d43588e0b04de001406285b30a0a30f201ec041000900de1fc800b02c2001400680371ec606a201bc00b02c200140068037009a30b201bc03d187a00345f28c3908da002c0b08169000a033406282d101ee086414880750d761d4c01b83f1186216fc53e8b7a807b30e4039803d185901ce006800b02c20014026c0f1035100f60068be508da002c0b08169000a031416880f70432135401bc56d0ace30ea002c00d17ca002c01b8005186603ac61b803d009a119c2348c3b187a07cc0fe8c25184201cc05780ad187215b426a4073807a0014619804d08ce30ec0fe8c21001a2f940058169031205842698c38809b00f40068be500e630840fe81ef187630941948005186600345f2804d185201cc61080691cfe30ac06e86b11c161de2039c0af000a30cc0348037009a30a40068be5050e002c0b38161062605a406e86b11c1637dc03940dd801a2f9401b804d18520a1c06e80748293052461c40af800a30cc1f3803d01d630dc0028c33001a2f9401b804d18520a1c06e80af184207f461d84cf18723da403a83f102a102be0758c37015e0014619804d185200dc06e800d17ca134c26e8c39187606242b68b77041230d43a7847107e23daa01ec0af000a30cc0348037009a30a415f800d17ca0a1c06e814b1856053c618803d0f6a021461a84611cfd053e00283f11865052e0578037009a30a415f800d17ca037402d80831c6600345f28037009a30a414380eb186e1ad40858c31000a30cc1f78208821700f42c340fb83de3092075c005114902be0028c330ac202bc61d8005186601a42258445187a30d40468daa815f001461980690892113c61b8e1d186902b60c9816080bf16cc0284005800a30dc01b804d18520afc0068be5050e0374745805180be30f2002c3cf006e013461482bf001a2f9414380dd0d1603ec2238c3d0d4216b40288c2b0116032c0328c21015a1ecc02d877b1c661ed475486b10e02001403a814b04d501460268c29001a2f9401b8287057e111c06e86a10b5a1a2c61e83cf01f6002c1178051015a30847668089011a308c61a81f903da0e4c61d8c250f7e08243868747053206bc20c40ad80162df40fa81fd03de308c61d8c251d6218a434681d7036d01460268c29045e020c223800d17ca00dc15f828701ba016c005877b1c663aa43588701097e01d4135816902961cea026c067006e00345f2804d186e387461a80ad18660a4402840ad809a1582028c04d186e019c01b800d17ca014461d845d0196017c61e80ad184e3eb46f84051889a02140268c37006e03740068be500be30f416180510d4a1ed42d6803b1be2309a028c00d17ca002c1c181ff03fa30bc61080af02be1ac4722404d806e00345f2804d186601442d685c1187a0b0c31280eb052203740068be50b0e00d4003803d00761e246188c270e7e16a4118871904c20a9416c40eb8c4a111c0068be501ba1ac435d87370ea61012028c04d186600dc168800d17ca37c4613803b051a161c35c8719054e09e40288f92809b00dc06e800d17ca171c7d582ad184e30ec01d828d0892013461e862501d6042a026c5c708d23e4a01bc00d17ca30b40a780371852171c1c04037801a2f941448c2d029e01a401b81c7184e013461586bd0dfe384c0ca87d9038e309c0268c2b185a00dc35e86ff1c2606540a780690822032c40a85b90b7e17f20cac22f185a053c2348c3d1c9a0a5a026c195186e30b40a78069001a2f9473f8af317da11843108c31186a00f402641c7832a30dc616814f00d200dc0068be5038e1ac4705894b1f6630ac61e84691cfd071e0068be50076161a0cacc2d07ea053e72c81c7186600dc0068be5186e2d9c2238195186a389c716874f043a30ac0458e7d18520b94310862d08e630f47b582cd029e2fb41418c26843b065461a8c33186e071c10e8c291cca3e4a10ec037001a2f94713873f1bf20a2435e419585ca071c0468e7d185230dc619800d17ca18b40ca8c3c838f30cc01b8e7b1c923b541728c3d186e18840e3822b1851071e1528443001a2f94166814f0506309c1558c2b045e1b420cac2cd0512053e0068be516ce) (ReplayFast.packedGroup 6 0x30bc61580110e52308a008c00718420014001800d17ca004c6128173019a2daa001c00d17ca06c4000800d17ca000c61782cf06aa30f2001c00d17ca000c008875e80270004002800d17ca03c461682bf058230a4617801300060a340088c268027000400280f1185a0b0461782bd18560b0c61e82bf185202f405c8007184200345f28013186600f435887eb097e085c2638c39021e30ea01ec005001a2f940038c21019a09c2009c001058230bc15e8c2b058630f415f8c29017a02e40038c21000a033406280c1001a2f940058b7d0ba6364c1908327213205e425f87850fd61ac2000c00718420014066800d17ca000405d8013007a3d8a009c001001a010400280f700262292020c0010176001c6108005019a00345f280f5186e00f63088013186611242258c3b187a174c1564013800e3084006844708aa114c61b8c3d00ba30ea008c005046209e433c80c3018200345f2800b16fa0c843ce8291186202c46164001800a030c060800d17ca002c5be8011002630a4000800306420c9c148828f185a309c1188037807a02c4618400384ee2ab413e4001800e30840068be502f2001c610800301f6000c02f86b10e6e1c240038c2103ea308c00880131852000401b8c2d00820c84193804d186601bc6138f57185608e405f406f800a3d8c06180c100162df4118803d18620994086404d800a001c61081fd187607d46118b7d055a3bcc2e540418006017c3588709000e30840fa8c230022004c6148001006e30b477c8c2b008208a414a40038022004c6148001000e308400280cd001a2f9402d8e11000600ec70a8c27062637ca000c00718420014066800d17ca020c04080b3000200246158c2300da0d7c35886d71c0e0532009c00d17ca001c610817901ae00440038c21009a004c0fa8c2300be1ac4705837f06261ce202fc005019a0034319401381ae004c002404d800e308400280cd001a2f940418081016630ac6118fbf0e0900de0038c21000a03c461281ef002703340068be500b637d2008c00718420014066800d17ca016c61781fb002630b40788c2502e60044614831f1cae00dc6134011802630b40088c2f001a2f946f98c27007600140038c2101e230940b980f5186e07ec066805b193630ac3f086b50c1d004e008800d17ca004c146828700be309c1188c2880270014066800d17ca016c0038c21185e07ec0098e330e021dec358804d18520c7c09f404d802200345f2804d00760102026c007184230bc0fd800d17ca016c00280cd1c46004e0088c2f000e308400280c3001a2f940058083010a00040048c2b186a004c61382330f8a30c402f804d0d621b5c0bc8ee480bf00345f2828704ee30a2026c005019a00345f2800b021601b47b180fc802730bc0068be5000e30840bc800d17ca00240038c2103f60014066831900dd00460038c21185e07ec00280cd018600345f2800b0626004c6148011010602140048c2b186a08e40268c310f8a309c02f8c371ec603d46128c2d02e601ba02fc00b010630ac11c8085186a001406187c5184e00240008313000e30840fd80cd001a2f94236805f185a03dc0378f6900e21ac436b8f99097e0fbc6198429187615fc5434071801a2f941468005019a01c2037c14d1c02352a02fc007184200140068be501e230940b9819f051e1ee2026c011001200041898007184207ec00280cd001a2f940268c2d01e230940b98f8f1ca501360088009000e30840fd8005009a3d8c36e404d8626001c610800d17ca013436b8179029901360068be50d620a4408540118022001461b8f6301ea2b8a008c007184207ec0068be50626004436d8c2c807b08c43ce4011800a00345f2800718420c4c0788011184900de01b877b1c2a1ac40018e52806f00140038c21019a00345f28083001230ac0a68bed1b6e30c435b8e508027001c133832a800f00140068be5000e03c4612818300be30a40068be50512017c6148037009a056c189803d1c16001400380f1184a03d461b80cd001a2f9402d80130f7237dc35a8c2b00de01cc61781f10596156c3bd8c3d088a0cda039c03702b6001400380f1184a0d7c79781e312221444472406f80be30a401e8e0b009a0c4c6fb8c2b000e3ddc61380e31705017e0268005000e03c451d404d800e00dc002800d17ca013461482dd0cee017a026c00b02be001400380f1006e0034026803d0e6e001400380f1184a03d461b8037097e03340068be50016111c7c185b1187a30d42f88c2b058a01bc0f9835280bf00f439b8005000e00dc25f800d17ca2df416e8df30b5a309c7d1827709b2089461985bd07b101360d484d3186500f60028007006e00345f28b7d007a30a416e8677009a30e4266823b04ee001400380f1184a00f41ca8c28809b00dc002800d17ca001c01e8c2905ba19dc35880f1184a033406180c100162df40c282731ca2309c6188df304620c8c3ce403d8d6200345f282890027001400380f1184a03340068be5030601d2003c037000e30cc26e8c3b09a630e40068be5185a00f46148287000a0334104874f002630dc224856d08e211d41f88f6b0c4a30c461a8c3d021616fc0a14013985a001407984da800f30b401e8c29057e00345f28287006e12fc00386b10e6e382c026805f04da004c1eb404d806e12fc00386b10e6e30b401e8c29057e))))) (q (q (q (ReplayFast.packedGroup 6 0x10342e285df0bb616ec2e08e9504c607fc6f991271cc200fc6f980410462012c2ed82630f36449c09a85e10bbe080c34e85470d1900fe177879b00f2194c6c48e91054a213c2b5879b0b5a05a4031819b01960e3406684431db6011c04b8095198233bc6678ce519c232ec6268061007e024a04ac09501aa037c61f4095879e11c43a787511c5a1bd41ea81ed19ba312404a8ce28647037424f902a83ff08c402585db00820634893827681f703ec56d834b137d03ee19f833b141103be077833b069625aa077c94d067e2562020c04b040608c46f98e09018237c433c80410646176c2dd838307022ccc18240419be2178402040cd874a1f3a04bc42501f6025c62540419be6012c7048df10cf203047528dbb1ee2080c11880630082176c74a826305de0e5c1978105006600ac0ed81ff056d01066f885c107fa37cc0258e091be216b407780cd1d4a36ec7b88407040608c403185db1d2a098c15282ef0eba0e641c68b330f9e00ac24d83a5037e306c0f3840d0a7e0f4c020842501f6025e2158ce88083025c0208ceb07260f3a020c05f00810f4e61f838918850f3e36086c31c5a1d4c1ea847119ce15cc65f43999be6012c7048df10cf2030410182310b760c121cbc5db070507b66b08d1d1a0631fc2b981ec872b13cc27e89e88727111c22584451ae90e462b4858c870708c47634381831a0586081816086f30a3c7e643738d2e3cda1aace89091242fa1a9cfdb056216aa1a1c03508ca3c0a19cc5a1053a17da15ec17902de2fba0c0cca103022fd214cc2bd053225ba19bca910aaa29ca194cb2d16a50c962cf85a104110c16031804920790b8652485ff14990b764de89c309fa26da16cc08300fe31d2164c2c91612182452442c98c0e181451740378a4200da121c29d0b42090a160cdcb1e25041e28b815b03460b0401684a1020e037487941e59f120792163c3bd03210b0e232841e854f1db43b587270f5e0a9a0e5c3e7045d00861b781ad03961bac6c58e29054d005e00b802100c644ba160c15b034622c40248144857b0a644b240cf819e0ce2156c49911b90a9e31b90fc85330dbc1b6896c852f17fc531429593a617fc4ea428d868a404a145d027153d0a1e41b8a0885070a0c2ff826a85070a0c47d834313590a0e1a08349121d09ce1a2904e84e317cc329426f927a082c474426d9cba13b2135c26b13520d0c47c426b86920d044864269860a108a133c3770f5108260928133006507b60f6820881bb19dc06e42658cce415a12fc65920c1075e29081d680e3122c038425d8a8242ba125c54111a108ee0c68e8e845f14347ec422b88b2123a10ec67d043908a634c852483a7074c070422780fe3442112c0e9086d00ae0158eec8447018c892421d8cbe2cea10bd0d321a908460728ef4841f014c6ee420981a208420ffc35f1bd640ec08281ea83fb19247f241fb8a7a120452541f98d36414a0f9c40b080e306a0f8c1350079078e2a1812f0a423ca20ebc133078612e20e3c275048506ce09781a88363164413441af8a2613920cfc75b0ffd066e45081310eb9065e30f85f4832b150425a419389d2040c861415f96320cc20a8c2ef1d8905360a6815f09e213fc2ff819302a2179c48241938bce28f20a8c1510bfe064c2f38a188327064c76b814b0bb221220c9c5e70676288a0afc14d0bce057a0a6c14d09fa37b20afc5ff146505360a98a1d0ad628e42788a3f032e05340cd815f144e3cb43cd836b12ba082c1c5872b1b1617fc7bc85331491057e19d899882a70d044cc414d829a054c27e82d71331054e16b81518bce053e2ff8994829b18844c7414b80e605263ae8ed702623a520a1c49309e2199c2a887a91eb204fc3ac91230f5a1e4c10787610dc213243a9844708e504fe2788f4a823f0dbc3d4410f8b9e17ea086c11f1c8605747b7410b8f561c8c3b48de481fb01a41cb40fb884a337a07cc01d005a050207bc053009e07a207ac05b050e0afc70840f38b4617aa075c1092065038e17787cf20d9038608281b681bb145c74940d78aee1dd429840bf8bf60ae42328fa8817b0db46c28721071502ee01882a2803700b400d826081730a7c15c40b18d363652057c619020101d60ad851300e609d476b8075093e0fa4274407580ea02b6029804b034901d60198123224d01ce17790a680e308642c6405f89ea017c2808503162101be04684630195017e27a805f166101b62408da280bf13d427f8b1280bb152c59f405196862c9c5a6404d809a24fc49684f112650136026866f1251013627e89268083247c49084fd124500f62868f26806f0eec7434035853e17ea009c255027a0c3a008c0331b0e0edc76c400d8c9e191c196400b820a1ef2003c24b06e2097a002c61f08ca17ea001c4351f1900060018313002230a40038c21000200146f98c27154a326c6154003801a004c0008005000630b407b82c300a1000e0088c290002001c6108005018603040068be500162df416e8041185e000c6158aa50592309c61e8df30462174419080368007010461780111852000c0038c21001a2f940098c2502e60014066800b047200f46118e67006a00ec61382ab04b9010600280f5186e00446148003000e30840068be5002630940b98001017a02e406682cf0b6e30f403686b101c233b201ec35f1bd5004600082cb058a) (q (ReplayFast.packedGroup 6 0x4bc87f8505041114be12b88891e720c2c1da83c507b1149688f8bdb07923fe2283ca7d081d141617e829b01c303841b44501890640da27ac3d90615137e10284de89d3018c02c44e198360fa484044df841a26020d9c51d03650de627b8dc0807700ec1bc439781020e5a05fc0bf0bed01d633b807489bb016c70840f581b203d2071c65b01c511f6177847c801f0b2c00744db85de43ca1edc3db0975136649d88e7041a25fa26bc3b100d90f361cd80550799135626a8f2486c341f41b044d587860ecc22483371a31134e27e84f314e513460d48103034d133e224830c899b0f0c02984bc898b378489a8b2a86532c8c1944437867e26f2213c2f1086e3cba175c2eb084d0d8609d8361061a0f0c1d983d889770c2c188813707b112e61ec8067061911fe23f82b481d3039415b40a781d2029a01ec209007912be327815e835f056c0d744a3866e12d2247c337091d06360c681fc88a700142fb4395872a114a247c2092239123632b859321b9122e0ae815e890f145c898447f814e0ada1bac12306e911ee2a8911a8443031411044798926154423c41e5835a079223ccddb0eb23d1c08b8147181511d61a28a7688e3063c49c401f8062007c130432986522d02231cda706551176062856488b7082c4a84457a0c61eaa229c9db09ee2772228c8cd183900ae00f802a889304f4224444f8a820f2425b84b5076e08221e4c54109360cdc10483c9097900460978010889b04ac1eb41b3842a06ca224c129006501c685b8070888f0bec889444586de15447a3444385de1d7421bc3a50615102624f8408886b04140a0443385e24102085c3771bae15340d6810a855b141c156442b8d36121c29e858e8853028c2a281e6884b1a7469d44238a7a0e8a16dc54505b510660de81a2882f1874065417399ae30540b98d24882b1d9c29b425d915a0c3412a824f0ca209741f9413985ca0aca008c13900210ae605190d881cf0ad415c80e705c9025e87d907a802b005404b41ed802a07b202fc01500bd011e00a8046864700541914325802a0c92107c015041d082600a8208821f00540874075802a01d2037c01500dd03ae00a80ea882700542cd4409802a3f42086c0150219038e00a80e2880b005475d43f9802a1e72008c01500210fde00a893487e7005445043ef802a3f7a1b2c01506c90fa600a90f887b700548734151802a05421ecc01521bd0f5e00a8e3c87ab005473b402b802a00aa1e9c0150d910f3e00a8e6a875f005478543a5802a16121bac0151b39032e00a80ca86cf00546c74033802a00ca19bc0151b0d0c9e32d80b085c701cc78142db8146431c0f4841120dd050e05182b8819300b425140c381ce0b8a03cc65300e700542e74069876e0652033c015026e4382032c0150146016416d854503d201e423c841b2101018e07882e480b3028c15d401786e204fa00ac01506960cfc3fb801506960e940338065065607f41b580c3002e1484293880700b241cc7978117100620043ac881e802f0e94032806703fa030c00a834500c63ee400b4063874a29c40318065034e0c9c31f867920e601cc3cd81351b66368403480630b02103c2d490c5016217aa039c3a500ca019c0fe80c3002a0d1400bc059002e1a1479288330782181441e4015874a0c9c0338065002a237c0398845066a21b40fe80c300b2149c00b86850c022242061c06900ca145c8864073864e005446f80c90186019c031881905ca0cec16b886d1812238c46d861f06cd00561938015028622da00ac3a5064e01a403380650a2e0cdc0398845002e0cd400a8fe710d901ce1d2832700ce01cc1e74143864e0e941d7865b0c42019c03285e511a62064302833b112221b4058832b100e0dd4471889d06d6050a1e7c86d067620621d7c845068220621d2c327074a0d341a48818874b0c9c3e6834b0f6d0cde2908a71064e04d442283372015005e0328063002e069a1b0c13b21ea3b6200bc215002d0c9e0338065064e0d821ccc31b1a6d0d9e30683a486c30d9c2f085e90732032430f80c305ca019c031836110ca1fdc30688b3074b304469e43618bc217a41cc806500c60cf419a833b193e1fc43db81a5034e0d8409685111b410e66433833b102d0d861b0836790e20cec40f43618192187c1bf80c305ca01a4032836110ca21543fb860d116633446b184c51ad10d86034837106762044401860d19aa33c46b7433780ce4224839432783fa20ec82f907286430a841b4423f8ca60d8411f43058a8612f2101c97b12ea15544c14095936224c41a2804a80f30224065404b86ce0cdc53f403f812a08c4025803f04f217042dd8df306420c9c10183050be900fe01f8147009608c46f885db04c601e413b439780fe021462d439381023882182c08d0ca60e94182438f835a428a1c6cf2306f90e0e19f898a83ff17042dd85f483db19ec2748d470ca2017a04ac231012a09e20cdc6d90dee0eba04bcd87097501861c7806080bf2d7c7f8404d80be013204ac04b0bb608c42e0912719364132049c093067e0cec4f8409393720d2c562406180c2115471740798cf201e201fc231007e09e203cc2ef065d01061c28389199900fe02585db1d2a170401f82af209900fe6f982310096176c131840b0082101c031803f0876011e04680cd033500fe118804b0406101c020840b07fa) (ReplayFast.packedGroup 6 0xa7c764443f9f9200ca121c2f904850fde17185d51e050ede2a08403076e1074183c2af087d0c0e3ab871b0efe169c1838303094e1e3a1f1c3470bfe0d1453c8a8d12c2082c4548a8280bf143c06583f70abe0f8c08690290ca2017a274c545013e4002172c29d0285079e20e803280b3028c2a284e9028601647a881e7053a407408282e50ff63e7c22046a193ba27844ed86a713a1134e20e83b10b3e42321f2c41b08be04621cfc3e1073d0e562f583e5081d0d1e1ca834709a518f611790d9055e17ec2fb846521ed0b76018900e838343c419f85a3210a1a441bd90d30cfa03bc2ae863d05ba04d430386a1042644dc42381c085bb19f416e834b21b626cc3d3463da10a1574211869b0c79163e28e858e8d6b06b443e42dd86960b72085c10b13ed1ace2ff860714350d561dd83548217042c4e546a98aa225ca353c5511fdd146e19f909286ab146c1aa46a385e23c7c808822e8d233cbc4d182f101c1167642989de899f1674267819f0519188e1a686908b3b133c0cf867d1dae03ea2c1c1cb1221133e1398ed70ab912361a6834b11e109ce30282728397072c0af41b18c1a06c223cc475068e0a520b6c5ff02d911d614b8a950c022982213cf23084d071e2ce81c68807167c2c14069893601a21c9c66708f10ae62a282b883eb07d41c9434384e6414214bc605052d08be01a8343083d057e32c84990cf6056c11781d702be0f161ef83d6876b18144ec42b18d521a8a0cfc5db0c6619f448882b103c6067a158c1910c6619f4488847505621a9c31983b5078a17940d780e7080613ca23ac6330cfa24441e283b505620eac35386330bca40fc0d780e707ae429c0d08b0f225a19fa201c3d7214d0ac631985e50561067e311819e835f0d2c3fa41a18cc6198423a419f8c6619f448881af0b26064435386330bca1ac4201819f091a056c2678353044206820cfc1af033e171e1a58394835f18cc33e891103221a9c1f885e50b2618cc35985c7035d1ace0cf84f3a07e13cc587419f83220eac319867d207e2c3c0cf89b0895f193425746b1880e16aa357c5ab04f2003230bc4030b55071e17c81c68a1b1264286867b02b6425a268c15b03450ac615883470c2d0ac63578a1b0c12298a0d4c407080606a426882b08d5f18043018a168817102c7f046ab84321012353c6332109039e7c880e68c6714bc76b867d058e18ca30ac6150dbd18ce35386328d531814303898c8c670d2c31946a78696179430b46a589f2379a351c9950c12274a350c34b13151a7e479913511e9019e09382ef0cb6093c03383f9019a431a348c34b11f102a66f580a8817f0a7405f422d8cc608b2345c3d5088104e60458087018204e2343c65b1d5513ee27d88fd13e213e45004677824604c4019466f8696185a054c0f7015118de0b68601160115761a5855c852b18dc14a8a068c8b0cec57046418bfe26fa14ac6010529053e301814e84f709ec6518ffa8c7f181455b463d8bfe35fa30ec61d11e9004e009830b049e0c5a31bc605052918ce07d855d867e157230bc617132e18244ea462387820642281c34b215113ee27d850309ee23d227dc9e909f623da30ec4f311e51866508860313310b3600d82cc8bfb17f451786011499185e30186011319184e14f80e08c2340245ad460f8bee17e42cf841e8bfb18243018b0a82db2d3c3028b02800305b400045d9880a17da2eac647088d173e17781230b9e0c3a2e8c3b10875173e0ab8447007e06922e6c1350eb9141e28384388b97182c7e445bd95da16f22e4c48307761f1a2e3c55f099d170e3028924830b43ec820417b8146135a0bbc17b030a05dc5fa417b97fa05ec65e436386fe0d8a2dbc3b3089105be0b7817f02ea32820b7cca902de32f210dc21b0b1d128e2d085b6827b04f425145b780e616dc0458290873301041c48398857b32f418d8d1483030af40c045bd95de0db456a45b9818a187a2dbc5ef0b0916c65538ac687bb08640d3439f873e0f740cb459b8bfe181458545738a8e0e8a25bc523096e1a246e644bb8976241c2ff890489ab2c743018a3485c315cc1704189866e13520bcc18919ae05e460a418982fa06245fa458d8b1a060c0ba8bf48b1b32f40bc8bfc81770bc41ec80bb0b150fae1f5840e8b17193c2c183d88b1338fc5a442a38546114a2c3cd9f081d16162cf82911b62187a2c1c41d0bf515fe2bf86030c0217fc515457f8afe291c3048b068aff18143038a2c8ae7180c3038b5884db192c328826c8977180c3038942881312ec127825509710a3e623840881fb03f414782891a6503f660082811809015602a80fc8813166480c84090065133e7d3819684bf166412f431787b2133a166cfd3052101160228f7e800b0a4430f80050b3e36c2148c5f70bf20234039428585220a141448c0c8523301c1488d3880c3018418d831719ad01867a78d4080bb16cc0304057858a0b341658d5880ab015402b831080a30174028456b822e374a028cb2f16ae1554028405d964e0174028456986160c340298da486ab14ec25e88dd113237a41aa4561890240da2aec6051369156609a8036878f022c12ec08701820b9415b4213826a097200acde3078e2f6c12c801483d7084c0f5455781164512299c2af0875141629385db077a07ec240806d14fa1aac20744d389a6299c27b8a688413))) (q (ReplayFast.packedGroup 6 0xcce20e90c6865f115c13243278c0a299218bc2f705f6431c20e844d05710a6e3bb87ab1e6509d62088d8284db009c11cc5a305c107fe105802083972a8c5478a7b023e297a0c5caa314f6428c54240278316009c1a6834b0c0e23aa0e3c34d06961a7a081d021020642520c5c18b004e168c0a581c6832b1dfc3ab84ab096218e45fc418b838e065401381cb031617fc303834b064e265a0c5c18b0f36009c2e3867f0f3e1dcc303834b133626444c9847b1291072e0e385590329071e01383450c0e0d2c4c441b3818a12141f54195804e168c1a582b081970a442fd84650195063620182af09ad05ee12783b7062d05861d88403083a14ca0aecc471f1637c4006407ba20a01ea071c29b210501de1a2834b135501ce0ca818d0979019e28b810700f608843ca83cf057500ae2a1812f20ea1f741e183b30c9a127419b863d017d009e039867d00ce00ac2d1802700ee177c01380730b4619f4015806700ee0f1c28783e71dae093c32d82550eba03ac0f6815d01c501de33d8ed7049e0954177865b0bd637c4198832d02ba0e340c48f1d08f9009e039806700ee19e40b082ef004e0e34874416180ee01cc76b824f04aa1d74033802b03121814246810902f612e2069c0cd01a501de03980670cfa00ac2d185eb0d36108c11c4073a202019e01585a300ce01cc76b88491e5a0e3403a407380ce00ac2d181af00e6144c0ad80dd07ce190c0fe903104ea157c0f680cb00ee0f72039c67d0396144c0ad867b0bd601ec34d9139099e041c6cb8219090e032a033c1610bbe00ac03381611dae093c3ae813502621e6c2448073018e0e341c8827908c501ce015806702c201c6038869b1dae1d74091813100e6176406582ab0c3505861e3802b0b4619f42f580670886058429e84810762033421c416180ce168c33e85eb01371d7409881230826110c3cd82ef0d4603340ff86a680cf2c3c03384f3013606bc015867d0c0a0d0c4d880a102c219e40d98f95014219e40d9832f065a055c2e0843e83670dac6f7860b02020df20b0c6510c9e0f5c1f083b1028f10741d440a181420efc036409ba07e124c015867d0b4617ac29389b10c0a0d0c0fc85490f4e3634116836b0c16051c4bb832a80cf06bc01585a300ce177c33e809b038e133a04dc53b0a3a0b74266848f07ae09d4119809b0366101c83a409ba042408c1b486a680cf00ac33e85a30bd60d542ea402b8056177c01580670eba0bbc185824f0136058413682ef0616093c3ae80530646049c11c848309c10c8e33d82ef061615a4147cdf1066109b62ef812905de0c2c104838d1be20cca104c50909320bbc1858053062e16dc08683df08ba38242c341618056177c03382ef0616026c01581610412093c3ae80530472120c1368273824e1382136c67d009a23fc78887990eae0bbc2b4826d0f4e0dac13c832a84db045c0d088cc82c30bbc185824f0eba3c8c0b0837d06560cbc2e282788413019c04d82ef06161d74029824f062e0edc11c409b80ce0bbc185802b0136177c424409b80ce1d7409182ef0616014c015809b0116213c3168290813700ac2ef809a8317197c331834b13e5026e03384430eba04d408b821d0136171c33f87990f2e1d5c6c5818b0342172c22841a19bc244d41a589e6831713141a589e48137019c3ae813502460bbc185824f00a6171c0c582e305220aac1be82790135062e033875d026a1e6c01586290ae5026e195818b08e1019e33e89110056019c13985df035e072c241867d202a40fc4d884fd0cbe026c05184e92286169a04dc51702b6041c10086ad0a923c5c818826d222207f41fe837d1f2203840d2407b82b60b7405683d71059019e01585df0cfa019c1398421068e00ac3108313161e405481f81a1092619fc3cc87970f3e1d5c6e187731e9a26c42a88d8d0aee15d426588c30f26037c54b847280cf00ac2ef867d0a4200ac139803707761a142418e9b0b9219243288a7d0136103c03d832f161e40540d0836b09ee19fc3cb8d8b0f5226c2015c67d0b4617ac01582090cb60bbc76b8255049e0a3a023cd9f021900ae0158ed7041100ae02385a30cfa17ac33c82090cb60bbc12a824f0eba00ac0848127212a2c5c2dd803f0ca61244191854509c2019c2009118864719f4296811705de196c33c85a3079a103c23683230cfa0134788879f0ee61e643ab84ad0d4223341a78dbf12510c8e2e1834f07690426177865b0cf215a423e9021021216ec329402b84121d7412782ef0cfa196c02385a30bd61fa411c8541077644640158448847318142464209a202011e2d1867d0bd6011c1f3851702b640c47de84a1093e07f413a82090472432419183d500ee0efc20742399dae09ca104c0ad1b621592023c0471dae168c33e804704120f8c0e3c5eb0a4200dc2a083bb0d0a446432883c9038e08e4810868b07020f5404d8395019508262678047878e168c33e85eb08f208241f1875d049e1e6c17783a507621ae483280470a670f5429946b98b4619f42f586a70b823f221f1c5c70cfa2c3c80a903f0cc6124c33f879f0ee60f8c0518f0e8413168c33e85eb08f2148401b80690d0a04d4099865104c6082413a86a688f319f423c82730d3a1e6c2b946a78cf2442a2eac605068511e62e685a308f1169e6af90a706d60f5c2e58dee83d7150c09781ea894f) (q (ReplayFast.packedGroup 6 0x4c01387e9004604ac5008a1512b2072c4f84023804604ae12a860502f604261a4892280cb01944cc40d38022168c069814b00260044069879b004e17340848f2f022e181c08141098c0e25745218a4f147e28e47a48a288207290c5278a3f052e28e206eca01142a278c14b89f081a7004c01380d30c0e0192069c607133101961a48908804723945008a15073e13ec4f88445139900860088013004e168c0108065004608e4177865b0eba049c76b80530cf6102424f8078815f28441a4894680cb056c0a584431dae127c06e88488047008400880230eba3b5c127806504120422032ced7049e1d7410483228047008400882ef0026168c079806f0036097c23e402180220bbc00985a300421e6c3ae8023081217ac03285c101a5008e3cd83910cf217aa010c0130022009c3ae8117004204d42ff80a08043008c00881390026009c76b82550eba008408440a196c22d5458f82971679021e3ae801080df3b5c00840658cf2040a011c01301e500860bd859a8023004c013881d0026009c010801100ca021c3038a1d0baa122434d8527085608642028635004602c2032c013004e3d94010c0870022149c1188027002618141a1853d014217fc81390bd0bbe07e410c86ab12ee0fdc037837d001a17d2008c0130042098c0a48087004e019400882f702560bdc84480af053e04ba095cf1f1e0206ac1b5818a8023004c013802100ca021c0088263029204ac1934011804e004c01089b114be0dbc0328263202a052404385a30c0a2994051801114f629bc14b813f022e08047e24065802626c401380210292098c043896300ca0bdc0f482f7015e09d20f4d01514f6072e14f8f010e620dac3d887a880cb009c0099015004226c452f896300ca29bc542814386de153435a81ad054d01960138013202a00842c18a5f12c629ec0e587ab0ed244f454240218042004c4d882630292021c013806505ee02bc14f8f1f1e0206ac1b5905d21463c84844812fa1e637c401885a1028608ba032c0210026098c0a4808700ca1754095c37d02b63cac6af82f905f60c5c13c82b91d4e04ac1f44065802626c480a8149004e3c843338341139a097417487ab0e4624dc1498f05141e16443c7849713f100462a280a3025e07ac03281e9182e435c202833900210086009814904c6405401082f7004e004c82289b1010e02bc1368275a1e600b4253426d9e020dac14f8f210f521cc43d84021804e004c82289b1202a09b41a089cd13c627e4105811b0a9a0082136c013010e26c480a850d004e004c8228f210682273412e87ab0ed244f44fc42638026009c11890b084bb047c4e642318026009c30381528293009c00981491ec9083e23783428293004c01385ff204d04e6009826c810f004c48840198776306c863846d04e9004e2d18675002600a400c808702720bbc0a486970bba373413c8331031e449c18741498272021c00985a305de022c33a8f3104ba052419641398bd2004c2d1910502720d52043c0130b460a0c00c80291dae0984046808701160f1c15b862d0bf1004e33a8831002503e617780f90eba0da41278ed6832b039c11884cd04c5004e1078013032a1d7476b8303051e3b5c22185ff0c0a058458143038cea1a5c2ee8dcd031e07fa147c013032a083c14783030bc217fc5ae4303841e004c0ca84430b9a1d741478031022e178426d8303052e17fc59c43038bfe2c72147ced7088600c43ae81170b9a1e6c17786750caa16b426d81ff031e0e0418483a1081e11b414785ff130e2cfc590820b09e215f216dc4f113c90a3e2ff828f052e18140b08afc852f1d641c28dd8851f18140b08af883ff0bbc14741958bd206540ff85ff151907fe1a083a8832b083c009852b0bd217840ff8195076a083c009852b0bd217841df81fe832b0efc1818195077e164425285a30cca17fc14b806700f601643028a62852f0edc24984f105361d5c3b4878f052e1ffc7a682e70756045c54182db10fa25840d581ad1e3e29721dfc341032b0f0c1e483cd094a168c30285ff13aa06544f7806700f601620cac6650b2213c40ca829a876b17fc54d41ff877e0d040ff85e9060717fc55041ff877e17a40ff85ff076907fe00983bf041e0d042f0815f009617a42ff8297060600dc84d8a5d022e25840ff8a82877f17a41df83cd8bfe26b21dfc0130bc217a41df815f07990efe2f085e9077e0f0e2ff8a0c877f004c2f483bf041e0f0c1e6c5ff13c10f0e2f483c3079317fc50943c38cd6164429585e90b4615442ff83c313960c0e181909b00550f0e174836f0f0212443428294877f17fc4f743038cea0bdc2f085e9053e3c7c6c48453064a12da0cac3030b4a06521dbc34114f10ed61a08a6c802719d4141820f0eba3b5c127825505de004c32a85e106d203ac19186530b3e102209ec3491255004e107867505060bbc3ae80130062147c1d98dcd0d1204f2141c5a30bd20a0a1cfc6650cce27b2107c3b50cea0e7c29585e90caa168c1aa814b0b9e3b5c3ae801f0cee032410743b5873e17a42e6835586aa0d04359439f8bd20e7c1a48354875317fc4ff439f8b4612ea07cc2ef072203e4187801b072b37c484a439185de3b5c3ae8137024e3a5484a40f981f20da613c901721290d562ff8607132d0d3e2a689f2866f0bec88b40a5814a10ea0a3c39f028d) (ReplayFast.packedGroup 6 0x14142f281030c06028203ac0590bca01960328603015d019e00f806f002601cc12d825300460bbc09a81890a820da42f2869d1e19016612b8ed68047179c00fc01305de004400f806700461d7408b80270696261459a8b470c262d6c308838f15e1008e033801f002201bc08b802706960044009801f00ce01bc08b805900e21a6c011865b0c12365458440739dae004a038c01100e20d2c5ad8b3516360a5c5a8407193d627ec505829713bd01be3ae801280cf004c2e6801a80bf082c7dd4059803e17aa013c9eb141616745044023932a0d2c524401f8bd2004c00d867505de196c00f875d08863b5c01881ff031e0e041d0839b081e008c80e80a704f20adc4d180788047004c00d8675003e3b5c0ff84430cb60bbc3ae818f07420e041cd83d5081d007e00d85cd0cea1d7476b8131003e36a4343401b8022006c010c62314120d244a2401b85de19d407c875d02520e5476b401380220084009801b1ee6008c013856122720472013c01b002600840088f730046195c2ed806f02b6016401382ad00ce16ac08382590432017a013c5e507820ef401381a880df004c00d8f7300de0d0c099801300363dcc00885e50045009e10885a9004d01be009801b1ee60074009801b1ee6004401185270042149406e84930bca07ec20889b100de1554069406f9362033403b901f0f561da429880d280b3191c2574023851a0a1a00dc0870027004c011815b0cf6008400d86570bb6145c257805900ce16ac87982590211016628b85e50bb6056c2d483f11f7a039c0fe4047808e103a009c0130bb6006a009c01b0bce016400983430bce1794099401386d6006c2f380230026078c06e8095003a405401081f3072626c202cc01b00420164079825900ce179c01185e5019a09e419581570066058408d40598036179c2f2812f0199009e03182ba804724442f3801b80260084008801b051a09ac14385190bd2178403d805900e5006e008801b051a1784143401b80260084008828d00e209ac011801b050e01d401390870aa21eac3d787570ee61804074909b00de13c48178f4c81d3274c1a08a60803728141a08a928027004c2f2801a803b2c3c875401b8042004c00d801d005a165c12880670bb6179c358861707820ef42009015122203340a283430352069423787950422056c1598f9101f9006e00985db0035037681f90d081a7034c883401b821e004c32b801b0cf6056c8798517095e194417d8fbd02be0ff41a981a48037004c2f3812b0036025680a8347024243aa00dc0130bce01dc06689b10c1a03a480a8563012a006c6be890301b9047608d80cc81fb067c07e90eb21a23bf480389ae81d3004c2f384ef026610341a180e90c920472099c601019904760098021021e179c80a80cd025604bc0c8825904f2164c03b89b10c1a051c04a80331b1a055c875811d21a103a60098021021e179c80a80cd09de04bc0c88259136201dc074809500360584107412f8bce0ef408d412b821e004c2f380cd00421484292811b8c020d0a03bc07715390336066828a821f24442f3801282130f140f640698cae19342ca806881e7019c35740eb8a9a1aa2074c03304f2111a034c67b07ae122c01940678b2e09442d5404b81d211fa009c01100260a342f48286802700840088013051a09ac143885f0d1235e42f0806680270044146801300220a1a009c675002209ac2f08655004201a40378013088e012c14f9058809701c401184f101d62a044af804b03ca296a075d0390682255408d829680d319d4008826b0a56373434485e100420654223801104d600840348073852a0d0423a40698776113c03480730485038633d833681bb189c6b340d3868a416a064c53b0b1d021e859891080430044010828d0bca00840648603019900860108011050e179401080870c060a2a039c521006e150425a844f026601cc0fe8233052206cc75b8506819b0d1480240c98696438a04dc6d70f25021e0a98a1c8043004401085e700eb17a403a40218bce00440104075a01a2a52038d0a5151101be8018a6a804f40e454c402394ea0d044f54021829e180c50c401b8aea3d1480f401384f2032458c40118026004476b838d02b9004e00885a30042008c0098ed700ea2122009c0110042008c009801b01361e6c3ae813508863b5c33c82ef0cb614f401380e10612033418340278a4e0f841d884810d4e00fc207401b8026008c008806f0b46007c32d867905de1664329875d026a36a2009c01100460084009802700de006c221818d00e2166a00dc06f0022008c01080130cb6021c09885a31fa6006c00f80f30162043c16182cc80f30bbc885402380420044009865b004e008c05881090491008e00980270bfe02ba010c0110cb6034c3ae8ed704aa093c01180eb0042110c796884920960df2010c0210bbe00440698ed7049e09543ae802301d619ec177865b01ba0c8c093807881bb00440698ed7049e1d7410480238046177c01040238022034c76b875d0042004c177802700461e6c22181350c26181406e8971161a2bfc57d8b0502862baa06ec41d1f92100c157862b0ba1008e00880d31dae093c12a875d022e0084009802700460374095812f02131814084412f8cb615143188272825700443ae8ed7049e0bbc12a8569086a3c7c13c8fec804700440698ed705de)))) (q (q (ReplayFast.packedGroup 6 0x14bc51386030bca2b92032c00d14b201bc48c8607144e033c0328ab105e2184c7974065801a0194006863f001a033c4b58ae90cb621bc1098abf01a202c456940d1801a050c56640cf825a3d0479782f50572003431f409182c6423c7e1406b801a0d244db405d882e040202dc67d00d9015e163819e80a70dfc42d404981ba23b2022c36b119609a201dc05306fe03a402480211a82011460a805b1c0a01740bc8d5d00ae00ea02dc053009200841bf8045182a03a46928183007604b44778e8f00c10116029804900420dfc0748e6104763494030804111de04b401dc37f01d2014c02480211a8200ec60a8e610476016c0308cd7129a23bc09181bb1a1620bc74189411aa900ee1bf80e900a601240108d410076357402e89388077014c0248021022e0dfc07482d1007608047028ee100c2335c685894d1c1e0e2c6db872d0d6e1bb406781d0807701ac1bf80e900a601240108d410602349401d8091008a19f486980ef034e3b9c4174091990e0b7c46c82a5105e0242022c04900a600841bf830101d23504692803b190e033c35b871f008a01841a840459dce03f41b98eb88077385c8358d35054a011401d405d81b20afc7028ee119ae3a7c685405b86fe040a02bc12d00da433c7fa404986fe03a4083805306fe03a402d8e61047603b40248e09025a03546a08d2519ae0a040f78d351eee385c1fe84071c9235546438d6d1ad635cc02b808301a2017206ac0ed069603a412283850bc2345c17583fd1c9234a42d98d3080b70d24029837f01d204241c2800702460434702812d03763b541c2810d01e2016c140828918062fec70b8e4901aa2fa202dc385021a03c419d83491a92301c67d8cc701b6016c04081f71c1e386c724855b1a9903560fb808106760d241658289183e2fdc60c844b01fe035470a410d9a2e0a245ff41099a820a2460a40fd86fe03bc122882e80a70dfc7f98db31e5e014c07e82ab208e179416f4107850a040e730893881fb0dfc7f18f2f03a624e207dc5e7134503e66e389ac81e714f481a40e981d218bc6f98ffb04ed03a62f0827c81cf003455c833b13b9029e33080a681c3192c85a40dd8682003419d890a81af003428140c589be09ba03ac0c51ea210a408280d70b260f2c6ef807505ca00ca06bc3b9066503162a280c50a02195c7ff868c818b377c2a286570d1a028c2c08ccb075d030629d8f08811f023c50740af87aa13a4270408f801a1912015c00d01f5006650389fb13d6006413290870c16281408089c904ce00344df40198f5e1dcc50389eb13f600ac00c895480571ebc3b987ab0dda1544352911b041623e4278857913be11b423789d3006e0eec2a08117011d006650389fb13d61544407801913a63fbc27c84f111f200ac4ef401993f627ac00c89df1416154405787551b1609943d4811f0c160dac42d89c88033426c4fa88f909f20062057c49309e23d343ff811707563d44863820113ea104406b40a78cda199457440a585e20d8a050c64d0c9e045204ac11704022dc2043c13521ea12da03dc51909a101e612b863280ef00341bd407584b209440194073801a4212038c00d0c5d0106020806f82d201b60068216808308040b4800d030e05fc0208e09009205bc0368cb0808305d4006816901da01bc036804080df05a40068175030e05fc66b8e8f196101b628a816480d300340e04027804e0ca459b40679a7e0a2460940658bfe2b92027cf1f0c9e00d2026cf751d5d011e1de81910b2617942ed81971d5e3c6c062847707ca10ec0278fb68087124c332855109e2099419790b90f561eb43d787570ec21dcc7a684c90aee010c3c983d1033500fe32b8d94804f0ca42c4402382ee05ca010c9b321d9007e64d836280371a64211401388be187a008c46b0bad00360098011001a006c2ed801e80371784006c013018e006c1c680c11f2600347c5401f901e0d2c46a401b8026004400d85e7035e207200dc8410682203a009c01f0bb6006c00982ef0cb6007c5998023009a007e009801f003601cc3ae805304a601a40a8401f8036004c013801f002217a4010401f8036004c00f802789b600c4011c4430295007e00880130042006c33d88750eba3b5c029851105de196c341801f004603840a080270812093c24f83df0736043422e8e09008d009e7e98261046e114a011cdf11dad007e33d865b093236bc104401b803e177c00d401f8036176c011801300de006c3cd82ef004e007c30986a6803f004c011806f026a045c00f80710246006c013844300623b5c33c82ef0cb600fc03283e106ce0fe42074065826a045c2938070804f004c011806f026a045c008801f004e0d2c170404d8022178401040238022008400fc5e10037006c009801f0f361fa4011834b069a1872011ced70f360bbc3ae8127072a197408b87e900ed006e009801f0f36006c2f28013003e1e6c76b82ef0eba049c1ca867500360164032401f803e1794009801f00b20134337801f0bca004c00f8059004617f4026c06f002601cc00f8253004601641de806700ea013433b85e5083a3f241ea85b90149013610e83bd022e016417785690bca23fc02681fb00da120453e8ea5081e13bc6f8867f06561e641b5875703421354812813d13c1013602680778cfe1e643ab81c680eb019c00f806f0026045c011805900ea) (q (ReplayFast.packedGroup 6 0x34c0de8f5d1f9e106c2f98653011619d4338809f102609fc051806680c702240128005015e089c03f808300fa0df463980d900c61bba06cc08300fe089c0de8c4118f613ac04582d9098e0232031cdeb07a600bc08280631ea2107a050c02506fa01fc002808318fa022463d8227004a31cc050809d011601d484e88d70bfe0262057c089004a001403f85f101b219cc33a867106f6204c53e827f01a6019c0de80ae81b300942f8865506fa034c7ae8fcf04e1034e0448025000a020403f8c5f18c2315c065c68f018f221c05fc36d0173003443940af813e028e046807f013a32442638c4e813f01fc6448c83188a131c45588bb0a9a229a04ec68f011a233c2a588c4811300940028fcb1b5a19541cb8f5d1f9e194c2b2807f010a020c63b846b08ce16640448812804b0014040807f0106027409380e3036a009403e80ae804b001403f8085013e0014006837f0049028603f808318fa31ec3478c72804b02e4012885b119617b416e822e813f020c14f8c76813b0a7c62a409991c20dbc441408d91760dbc43c40899dd63e44637405d8c0a2232002c5e9000900c60408085010622f406a80e7205a3c62002c005014600c4046808900ba1804447405d81020214041860100b902260028099013a0222049c85d066a03a2044c07d1e3e0a7c32782ff019500c6040808511922384460806f1e2615343b587af1e8621a417b8f1e800b022434b80a3010202140418005006201bc300889300bb21dc02e888c80df0204042808311c2220c460805d85823c6201ac081010638a401a88c51e3221ea01ace291b92020404280831e2614dc443863b06b900c644786011191001600280890d2e02740da80f9006900160188089000a0abc833869701460174037808d91c21804449406f9f96022c040806f110222fc08a88ae811706f427586731f9e13b2037c6971fd61994040808300de18142a8835b10ed017604c809d00fa06d402e889505c500ce2ff88d68063022400282af20ce1a5c05180dc800b022434b807d0066026404e80a3036a0a7c02e8031000900ce03e80890d2e028c0458033056a39d420f408b805e37aa019c1d503ba027432a829d0be600cc6c881110d0102260ee86550d1901be45785ff1169019e6388c9d0b66323a02ac813010201fc0418c55072e36642f88c5318c216cc1fa8c58809f00343eb401d80e6007400681090cbe19f40e0806d0c0e196c8458cb71e82035c1bd86510c96193c17a806f09de043c27e81c301aa013c04487ab0d2a152482484e304f63e2c1ef80550812088c0338992811319f4036800d03823d0432782e7196e1c8c302835706b2043414981ab1f1634ec07b858a80df19f40378093011217fc07f40898cfa01b400681c11e82193c7c5855d0906134c27483d880df007406b81090926013c3ad84aa809f19f4036800d03823d0417982f507560eb4086804f0906109200ec00d03820d8400681c10cfa01b46e8810902d2405400e87dd09ee3c443cf87730f2e370c3cc876920e215443d382cf0cbe19f424880d9045a132406984551c820de406f8f34809f151408c8441013e048a025c00d02d201ba01ec5a1017d00a601e802900d900f601e80290a12003424c867310ea1a2485683f1032500f60148f150d1221d40364031806200f2014c0291e2a1a2411e8499101601c2014c0290a7600340258089011a031c7c5804f0aca191c0e2842c80973b041d98029007a12cc24c81d70a1200cc0ac81a3076612640eb8ec1005200f40198159096614ec6e8850904423e9c025829f011617d43858128811706e4050404b8bf6183c02583ef196500f62d0812a80530ecc1e086590d1a07c40148557007a18a419c4029a15a04941d9849903ae3b040148325025e00f2014c0290116040c090412f87663b04095c29d024104a61f88fe8824f00341bf4123811a079a090c5f7058617ea07bc68901ed047e0db8234823b12fc10185510239006600c8a0a823b152c4be411b86920cec48b411586de428a085c05b001a0cec4894049866a012206fc0df03e903f684f86890479016e08588f901fa17a402d88fc8217179c03640fd8bfe0252078c46b0acd025600b80fd1359005e00689c1022a00344e080ff1422036c4ff852b142603c44f7801713c20d846e7810b12ad005e1b880170eb202547ac40db801a270406d833f1421045619e88fa81b7284c00689c106e2036c4fb89cb0a2227bc85181ab01fa10cc4d6410f801a3602067c341019d0436006851a8127003404940ef801a03ba00ad11f0029042600690f0820f003483c41038b321612080c385073103e62cc84a281b727dc07c8957035a00344e08a130a22036c4f740fd801a371a07cc0fd11f60cf407c40fd8a7e085407e80ff142103f628880fc81ff00346bf40fd8a523dcc2058cb881f300344e040f18bce17a450380f10c0a2752078c511062617a407c833d11f627fc2f38a070c0e265c078895709a6109c08540f190ea1a246ea8f41025a028c17a90d881db06b482a8f1881d3405407485e1151503a680a8a910bd22a340068a531dde1eb43be85e7151206c44d340dd82da18da06dc377214503360668301019e284206cc22d06321e9a00ac541002903560068aa90676271a068c5950b55033e19d806480df0d242da4065801a29640328adb001a) (ReplayFast.packedGroup 6 0x1f8a004c0010fae1c943d780090d26182c029400b800200943f687e50016013a012c033007a0094425403d806602040428eff0dd637247898839066a003442b4035889e3a1c016811f007900ce01980010102021477f86eb1b9200d478988050092016434840498676215a019c0030102021403f88c51dfe082c37584151b9200d42488495092e14d417888a311761524339800d0a16021c0c284e6804b0cd405c401f8fa6003419d87d6802702040418f191105003e42185e5107d0026000808101063c643ed40058192030488e8225085e36241cb40018002000e067881a8003433c0068003001e002400680030002004c1b98093000a002c415860311c1001600288228027003400180010caa004c00f88230c06182443488510d2e366a00fc00b066a212a005c3710015004e0408085119e217485088aa801f215c19a8838801702040428f131c72375a004c00d000614ac00480490f8100260258003801a000c178830d000600246ea82f1030a007c32a81372182002c0098025001e083402a402580fa021403f808318ca31a4150835f074e0d92009c08500fe020c6d6800f00aa08346328c6b18c631a461f835f0be2319c636831f0d1e21ca007c85d06762022004c4330007003400180010102021403f837b00122094443884d06e2342464281dd1e7a220c16a80c31ab50026000800306f61954040808500fe0024415887306da342464281dd0c063cec47040098002000c1bd808501060dbc6a8808101063c64392876b010a002442e8f1310ad002604080831e321c9c3d886930c160902002c60310d1000e7e58083000a000c00780c70011003e04180050006003c006837b109a0dc46ab400f8006020c002836f001301dc6ab4003801e204c002800100063c140044003800a003c4098013000601fc041800d0bba0dec63981d50456346c2b88d528027001400180330049003e0028003004a00cc0018013001e076400281d50002020c006837b1a3632bc1bd808302fe015428c8d5506e615bc00440558f820cec02d401380060014012807f0106004c019c371001a0dbc4264025804a000402a4025910e01fc041837d017e31ca007c5ad000a000c000807f010629f4012800f006622ec02a82d90982131c63c8c410a56303a02ac82b03ba180c79e88e08067020404185510cca2c5443c4025800a000c01981d500ee032c0418d1b00aa354c2b88024806701fc04180cb00270df463940058006000400280130bd2030c0ea837d1a45004e00085f1000a004c2f4837d00fe322464e8c990132189416f8c80802700142f880550002366403f85e107ea019c40940058006001400985e11f9e17cc1be8655037a3d743298673013a29f404f4013800a00042f880030caa07740ec81d500aa00cc34680090186018c009868303aa076420c401383aa0764009868300dd004e2b68cab1a3e004c0b881bd049901be6958d210c4a02641be8d2480c717c401980c30ae215bc031806f181e1a0c6908cad19d605ac009406f8a56068c0068f5480c715bc2b880630a3201ec690837b070e35c2031c56f0a2a348410680138f760b543e540058006001433980010be619547e7823e800b00142f8807f06fa322c2f081bd14fa028a002c001001e17c432a81dd03aa015434680050ae215bc3418d7a800b34b42b69076800700142f88001010201fc0018c5f1a26009402a8d0f0066030c683862500dd000e009800280ab17a41154013800217a411585e100a9000e0008655010201fc0098c5d004a00cc03780c31a0a0e2467c80e503be07840018683060a343416a814c80671a5c7238634804b00040124013800200cc00980258012178c0124013810201fc2b8801300de18d47238dc518a100ce34b800900de004e301882b0a9a209a002c0010102020c1138d01002600cc67e8063000a1a0c67f856d001300244144005873a000432a800480c70e7400086550d2e00160028024806710c422c860e800b089c0408083000900964148607118d004e04080831a02089c00080130d2e08ac67e860b0102020c007856d0d0633fa009c60b044e000432a80810106078467a800f0ae233f4315822a801f020404188cf01aa20a458a866510261774004c603119100162b881e119e90006002806300fe0214012800106fa3212000c08500c601fc0028001192e004c0128397037a312c0448c95001202dc05980b5013a1a3c25f888711260db40aa86010c2900060458025000a018c1cb81bd0112021403f837d190a0004007851509c9003e25f808500fe0e5c0de8c4b001e17a430f400f815602dc042807f0b5a174c0078c6e8003001403f808500c600941cb837d190a022c0de8c4b0112325404684c70986323464985bf072e01fc042861f1e7a14ac1fd81db125e00045f34013810a018c03f8005004a0e5c0de8c4b011232542a2909d087a431c1be8c850066325c0098075011a0fb42638c8c80eb16b4042807f189602ac05b84bf001e31bc2e983ff09c900ce002808500fe018c84e802506fa321404c8075011232543478032811700940028063011201fc042808318ee0e5c6f581131eba06f46258c950caa0df4642808b08d217bc6468653098e19cc046408b872e06f4042807f192a325c2fa809d0a2a32ca031c089004a001432a807f00c61194230837d0142))) (q (q (ReplayFast.packedGroup 6 0x41c017805504ae164c1e5800b09e9013600180508053013c2f28059000e00a4026404f8052001c02780598052179c2f480070afd015e001803700061814300802b00e2179400b401f8006007a023c003008d00f6001803c805f000c0174035853e00d40384055800600da004c0090199014e004808e80a3002430c404f801217f2026c0090591012e0048244809300247fe404780120d42022c0091401010e0048a14807b00244e640378012275a018c009133100be00489ae803f00244e1401d8012278a005c3b901a1002633e8071003a19f401580030012179406d86030062000c00683828013007433e802b00ae002c6ef806d005e0dd409a80090bca1a742a3801e805f19f400e802b00ae00c479782530b2617942ed82a2801700c4006801d0cfa00ac02b8ddf00da000c0df81e301ae042403983db025a422c005802f009a104401680a9194e14fc21b4031803a19f4015807900e10076034801d0cfa17fc001806d22720252013c0311d55008e01880b0803f00c4346401b8006424402d4007807a00dc2f4851f008608a400683bb1d820014048824b02763b0c24d85e7003e236400d8007004e17fc028400786f6087c0118007053216c410384f91a5d008e10f802280370dec10f80d50b7a006c011cd2709b217fc062401b805a24bc00d8023035a010467b4043806e092c01e813b000a147c2a08ec10ac642dc34c8481043500f601b85e90bce003401e8003012a00fe2ff89a8807b000c04a83350c8100de0368037026a01c200fc5412232007c224402180060082016c03d066a00b201ec00d000626ea016c02d007a17a4001804313ea17fc00b403d807e00f2021c52f007e010c2f38a410c062d2a021c03f0bc600f201fc00d000642aa01ec00313f100b600189a4803f00b40db801e806b0034052403380060252018c6550cb601c2012c54d092a1e0200fc2fd0641006e08e820301d625e200ac00313d9000600080f48027000426e400f801e13d412783f2801f09547be400386760d04001834b00c9002e319825b00f2377c07780bb1e81002620e804680070034005800f001a17a400580130bce2b642f08adf00122b9c00d8607144a16443328015158621ac001896909a61022001c00d0bd2002c00985e715b2178456f800915ce006c3038a250b22199400a8ac310d6007c001830b09a60e92001c0090bd2002c006801b15a22b9c0028abd05e2000a00fc00d0bd2002c0048ae7000a006c5688abd1ba6000e55781430005006e004801b002500560068005157a124c5738ad1052e13c408b829b22061e3a009c5e7001600342f48ad90c0a2ad2007c5e90235002e004800d0c02002c2ff8ab30c0614bc50f400b8bce003c00680090c02002c00285e10bfe218c56b8abb05ae183400990b5159e180c0218a231582134c02284091ef2017c4b340138c1a001455d86731582010c00d8ace801f00342f385ff15b9002e00685ff06922452004c341001a01cc52c85e914ae17fc2f38a54800b021c09a8f3e80070d2c06785e9067600340018ac90bfe2b2a001c33b001a0d04528834b019e178c56586030a5e2882000c00d000600041a587f880070cfc000c0050002000c006882280070004002833b0fdd000600080050006002400582010416081440487b90a52180c04a85e508560ac2005c0030012002c16a80950c0e178c406400b801a00243fc80010006020403f8083066a1fcc4108371017a0e2c3fe872d1ba61bb408b81c8801300340018009048e180c19d88610bc621a2004c2d3000201fc04182a900160814004400b80021c54378808100fe0732004c00d00120cec43485e50c0e2182004c00105a601fc04182a90e2a1bc477f87131b160034001833b070a21cc42e87c11ef242d433888128003000400f400580060004040808500fe002c00488c50fda233c00288a31df612543b684150de6081478381cf0fa2212c08b80e106190016001800b0012233c34c80010fda2314040808500fe08f445d84970a6e10543b68201040a1bcc3e881cf022e0012004c00b000602040428009001e22f400980e7002a1bac6e48539115619cc006885d066a03a419e80870f910056005800f0012004c07388bd0006020403f81cf022e005406a836f214603f445540158006002c0078009010201fc0e682050f92073c08b801301ce148c000807d002a231c3028035111d005600a888f0c02178c4644013917a000c040808500fe129477d80310eda1bcc78381cf0ad603a2007c003001e0024019803d0026000c34c86550d1a14ec28888968027000c01985930bca1a640008081010a01fc0418efb092a1db407686f30e4e3c1c0e7803f022e009430080130d46210a019c0030bca1a644608805006614f4300888c80670e8c1a08838801f003c45f800301e60172007c0030d32002432a8081010a01fc04180330c0a1a3429d889b1df612543b680ed0de618044408f07039e15ac007403d8102021429c876b0f5e155424b807f010603b47a190a31ece10541b5860b040a216c4268f73021500ce040807f010600cc3b686f30e4e073c78c8117004b000c040807f01e6009443b8f071ba620d2019c081010a3bec012c0030d32195434680f30a76222a004c00100161f9c012876b001a0022012c0030d3200043f28081010a3bec29c87df047a) (ReplayFast.packedGroup 5 0x6c27f800f12a6087c28a8d24801f001c0008515000e00740b4801b000200a400484ff000a0dec00f803b1e6e0c443448097001d002619e806a800b0dfc0108ff280030dfc00081671d724482000c0070002178413d4001800e000c012805b003e00240118007000208040048003004a016c002801f003a13bc00c81a3022e04b42f485e1002e00bc4fe8a030c1a04044818cda8003001c00e8003004a016c002801f0022000400c802a8003001c00f80250006016c0028009002a00044ed8013004714ac66b4013803e328427784a9034a101c6694001800e007c012800300b6001400e8009198a004400a8f2f194200042a8856310fd000665e800300b627144e789f313ca0c74278849319ae06745fa803900023ed426540018aa6153c000838b017a1cbc16287730af6004a00ac0070022002400f8cbd0006009402d8005003a04b40cc82210076159c00c8cd9002a0b6c4f94015800e15442f485e1002e187c01180148023001c004801f197a3314001802500b600744de8a03062a004409682210bd2178400b861f13fa008e30688848023001c00e89e900b600140738493140619a400f8cc5061a192c32780230a9203c42b38781110a00442d789fc801300240038003004a016c002801f003a0c04100802d0636009c27781a3022e04b42f485e1002e00bc4fe8a030c1a04044818d44804f009c003402f805e00c43ac845a8063082c4a7402f8416256a016c003137226f44e28047136e1c7404d875880130074001801f001200b40038009004f000c012805b0a560182004c0070012000c012805b000a007c00e8019057a001c00e8003004a016c00280190636007c110856710fe130c4f985e90bc2005c30f80150c1a351200cc9b9137a13c44db4009800e000c012805b003a32dc7a086510c9600242778dcd015a179c34b8017004e17fc00c4009803a000c00f8009005b00ac4de4009803a007c001831b005a158c0048d42804b000c00f801d02d2006c012817502fa0cf4015c9b91e962712012c169003e00940208cbd1cc23dc41884025803e00740b4800302f216348658f8700473364004802c804303ec003401f801a008400385e706d6268c7f9401d800e1a641d18007000617a42f3853d0529003e0c08f7102dd0026004834f13d100262a585551405001e02b80070011002e269800e8013002c00e8003001217940158605006d00760058033003a000c021401d8062008c00680350096177c02980a7005a00f4029801d05da007a00ec02f005616440018045004a0072018c02f0056181c0018030805f002c2f280088017002c310804c801717fc01580490c02)) (q (ReplayFast.packedGroup 1 0x1600380030bd20252000c00d000e00042f38003000a016c28c8373012a17fc0a782952266002a002c007000a0dec00080290006007c00e81690012) (ReplayFast.packedGroup 0 0x1c0028335000600042f480950bce00fa002c0070006003400285e70c81))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24804 : (runProg 6 (evenMask 217) (s24804,get4 s24804 0) p24804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h87 h94 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24804 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4150 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z5176 u84 84),Z758,Z758⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6801,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4399,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R Z5391 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z2067 100),Z6989,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u116 Z3102 116)⟩,⟨⟨(R u1 Z402 1),Z4774,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,Z5732,Z1288,Z1288⟩,⟨Z2258,Z7340,Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u28 Z560 28),Z5039,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6038,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,Z2495,Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4187 u84 84) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5214 u109 109),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1924,Z6884,Z1924,Z1924⟩,Z2878⟩,⟨⟨Z292,(R Z4586 u127 127),Z292,Z292⟩,⟨(R u117 Z1067 117),(R Z5416 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z7044,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3318⟩,⟨⟨Z464,Z4852,Z464,Z464⟩,⟨Z1378,(R Z5787 u127 127),Z1378,Z1378⟩,⟨(R u100 Z2283 100),Z7440,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3589⟩,⟨⟨Z594,(R Z5078 u84 84),Z594,Z594⟩,⟨(R u65 Z1700 65),Z6138,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4292,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5290 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u118 118),Z6905,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z318 71),(R Z4639 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5475,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7197,Z2194,Z2194⟩,Z3375⟩,⟨⟨Z488,(R Z4888 u127 127),Z488,Z488⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5817 u109 109),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2391 126),Z7601,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨Z653,(R Z5099 u84 84),Z653,Z653⟩,⟨(R u100 Z1752 100),Z6334,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2646 116),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4347,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),Z5367,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z6931,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),(R Z4727 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5501,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2235,Z7267,Z2235,Z2235⟩,Z3430⟩,⟨⟨(R Z541 u79 79),Z4949,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1490,(R Z5872 u127 127),Z1490,Z1490⟩,⟨(R (R Z2449 u79 79) u109 109),Z7714,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3719⟩,⟨⟨Z693,(R Z5154 u84 84),Z693,Z693⟩,⟨(R u100 Z1794 100),Z6654,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u116 (R u100 Z2700 100) 116),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4163 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,(R Z5181 u84 84),Z773,Z773⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6815,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),Z5397,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2073 100),Z7006,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z422 65),Z4782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5741,Z1322,Z1322⟩,⟨(R u100 Z2270 100),Z7364,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3517⟩,⟨⟨(R u28 Z566 28),(R Z5057 u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6070,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2502,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4227,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u54 Z1936 54),Z6888,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u116 Z2909 116)⟩,⟨⟨Z296,Z4594,Z296,Z296⟩,⟨(R Z1097 u30 30),Z5424,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2151,Z7073,Z2151,Z2151⟩,Z3326⟩,⟨⟨Z476,Z4861,Z476,Z476⟩,⟨Z1386,(R Z5794 u109 109),Z1386,Z1386⟩,⟨Z2287,Z7470,Z2287,Z2287⟩,Z3613⟩,⟨⟨(R Z598 u92 92),(R Z5082 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1706,Z6178,Z1706,Z1706⟩,(R u116 Z2602 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,Z5301,Z879,Z879⟩,⟨(R u7 Z1986 7),Z6910,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),Z4663,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5482 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z7224,Z2210,Z2210⟩,Z3385⟩,⟨⟨Z499,(R Z4904 u84 84),Z499,Z499⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5827 u109 109) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2401,Z7623,Z2401,Z2401⟩,Z3670⟩,⟨⟨(R Z673 u30 30),(R Z5109 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1756,Z6374,Z1756,Z1756⟩,Z2651,Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z5375,Z926,Z926⟩,⟨(R u71 Z2022 71),Z6940,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z364 71),Z4748,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5508 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z7278,Z2239,Z2239⟩,Z3449⟩,⟨⟨Z546,Z4963,Z546,Z546⟩,⟨(R (R Z1498 u94 94) u125 125),Z5974,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7729,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3735⟩,⟨⟨(R Z703 u94 94),(R Z5158 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,Z6727,Z1805,Z1805⟩,(R u116 (R u100 Z2709 100) 116),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4170 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R Z5190 u84 84),Z780,Z780⟩,⟨Z1871,Z6838,Z1871,Z1871⟩,Z2843⟩,⟨⟨Z268,Z4546,Z268,Z268⟩,⟨(R u28 Z987 28),(R Z5402 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2083,Z7021,Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5754,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2274,Z7392,Z2274,Z2274⟩,Z3525⟩,⟨⟨Z577,(R Z5064 u84 84),Z577,Z577⟩,⟨(R u1 Z1666 1),Z6090,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2509 57),Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4260,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6893,Z1954,Z1954⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z306 7),Z4602,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z7141,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3351⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨(R Z1391 u92 92),Z5800,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7485,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z621,(R (R Z5087 u84 84) u127 127),Z621,Z621⟩,⟨(R u100 Z1739 100),Z6238,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2629,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z5319 u109 109),Z897,Z897⟩,⟨(R u7 Z1993 7),Z6917,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z336 7),Z4675,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5491,Z1182,Z1182⟩,⟨Z2222,Z7247,Z2222,Z2222⟩,Z3412⟩,⟨⟨Z517,(R Z4912 u84 84),Z517,Z517⟩,⟨(R u28 Z1418 28),Z5841,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2407,Z7654,Z2407,Z2407⟩,Z3692⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5138 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1779,Z6390,Z1779,Z1779⟩,Z2657,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4366 u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z942,(R Z5382 u109 109),Z942,Z942⟩,⟨(R Z2052 u36 36),Z6968,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R Z4757 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z7287,Z2243,Z2243⟩,Z3456⟩,⟨⟨Z550,Z5010,Z550,Z550⟩,⟨(R u32 Z1560 32),Z6002,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2463,Z7787,Z2463,Z2463⟩,Z3754⟩,⟨⟨(R u7 Z713 7),(R Z5163 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6744,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u117 Z2761 117),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,Z5202,Z802,Z802⟩,⟨(R Z1897 u53 53),Z6874,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2852 117)⟩,⟨⟨Z287,Z4562,Z287,Z287⟩,⟨(R Z1049 u53 53),(R Z5407 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2112 121),Z7028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z456,Z4811,Z456,Z456⟩,⟨(R u28 Z1347 28),Z5772,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2278,Z7420,Z2278,Z2278⟩,Z3550⟩,⟨⟨Z585,(R Z5071 u84 84),Z585,Z585⟩,⟨(R u65 Z1692 65),Z6114,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1971 u118 118),Z6897,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z314 7),(R Z4618 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5466,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2186,Z7167,Z2186,Z2186⟩,Z3357⟩,⟨⟨Z484,(R (R Z4882 u109 109) u127 127),Z484,Z484⟩,⟨(R u28 Z1398 28),Z5808,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2321 u61 61),Z7584,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3644⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5093 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1744,Z6294,Z1744,Z1744⟩,(R u116 Z2642 116),(R Z3979 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4340 u109 109),Z88,Z88⟩,⟨Z909,Z5325,Z909,Z909⟩,⟨(R u71 Z2007 71),Z6925,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z340 7),Z4699,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z5496,Z1205,Z1205⟩,⟨Z2230,Z7262,Z2230,Z2230⟩,Z3424⟩,⟨⟨Z523,(R Z4919 u84 84),Z523,Z523⟩,⟨(R (R Z1470 u30 30) u61 61),Z5860,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,Z7659,Z2425,Z2425⟩,Z3710⟩,⟨⟨Z683,(R (R Z5147 u84 84) u127 127),Z683,Z683⟩,⟨(R Z1790 u36 36),Z6478,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 Z2694 116),Z4064⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4387,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z966 u84 84) u87 87),Z5387,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2059,Z6978,Z2059,Z2059⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,(R Z4762 u84 84),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5714,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z7302,Z2249,Z2249⟩,Z3493⟩,⟨⟨(R u28 Z554 28),(R Z5028 u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6018,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7831,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u7 Z720 7),(R (R Z5170 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6761,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z768 32),(R (R Z5177 u84 84) u127 127),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6802,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4411,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5394 u109 109),Z973,Z973⟩,⟨(R u100 Z2068 100),Z7002,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u65 Z415 65),Z4777,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1291 28),Z5735,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2261,Z7346,Z2261,Z2261⟩,Z3503⟩,⟨⟨(R u28 Z563 28),(R Z5041 u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6042,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2498,Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4195,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z809 u79 79) u96 96),Z5216,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1925,Z6885,Z1925,Z1925⟩,(R u54 Z2881 54)⟩,⟨⟨Z293,(R Z4587 u127 127),Z293,Z293⟩,⟨(R Z1070 u87 87),(R Z5417 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2131 u109 109),Z7049,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3321⟩,⟨⟨Z469,Z4857,Z469,Z469⟩,⟨Z1381,(R Z5790 u109 109),Z1381,Z1381⟩,⟨Z2284,Z7441,Z2284,Z2284⟩,Z3591⟩,⟨⟨(R Z595 u92 92),(R Z5079 u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1701 65),Z6150,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4303,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z5296,Z859,Z859⟩,⟨Z1977,Z6906,Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4646 u109 109) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5478,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z7199,Z2196,Z2196⟩,Z3380⟩,⟨⟨Z490,Z4891,Z490,Z490⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5820 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2393 126),Z7602,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3661⟩,⟨⟨Z654,(R Z5100 u84 84),Z654,Z654⟩,⟨(R u100 Z1753 100),Z6354,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 Z2647 116),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4348,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u84 84),Z5370,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2018 71),Z6933,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),(R Z4730 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5502 u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2236,Z7272,Z2236,Z2236⟩,Z3443⟩,⟨⟨Z543,Z4950,Z543,Z543⟩,⟨(R (R Z1495 u94 94) u125 125),Z5958,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7717,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3722⟩,⟨⟨(R Z699 u94 94),(R Z5155 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1796 100),Z6674,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 Z2703 116),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4166 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z774 32),(R (R Z5182 u84 84) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6832,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4515,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z981 28),Z5398,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z2074 100),Z7008,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z424 65),Z4784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5750,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z7366,Z2271,Z2271⟩,Z3519⟩,⟨⟨Z573,(R Z5058 u84 84),Z573,Z573⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6078,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2504,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4251 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z819 1),Z5262,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1937,Z6889,Z1937,Z1937⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z302 7),Z4595,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,Z5425,Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z7077,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3328⟩,⟨⟨Z477,Z4865,Z477,Z477⟩,⟨(R Z1388 u92 92),(R (R Z5795 u109 109) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2288 100),Z7479,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3614⟩,⟨⟨Z599,(R Z5083 u84 84),Z599,Z599⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,(R Z2611 u118 118),Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z885,Z5305,Z885,Z885⟩,⟨(R u7 Z1987 7),Z6911,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4666,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u7 Z1146 7),(R Z5485 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z7226,Z2212,Z2212⟩,Z3386⟩,⟨⟨Z503,(R Z4905 u84 84),Z503,Z503⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5835 u109 109),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2402,Z7627,Z2402,Z2402⟩,Z3689⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5112 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,Z6378,Z1757,Z1757⟩,Z2652,Z4039⟩⟩,⟨⟨⟨Z141,Z4360,Z141,Z141⟩,⟨Z938,Z5376,Z938,Z938⟩,⟨(R u71 Z2023 71),Z6943,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z365 71),(R Z4751 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,Z7283,Z2240,Z2240⟩,Z3451⟩,⟨⟨Z547,Z4964,Z547,Z547⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨Z2454,Z7772,Z2454,Z2454⟩,Z3739⟩,⟨⟨(R Z704 u94 94),(R Z5159 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1817,Z6731,Z1817,Z1817⟩,(R u116 (R Z2714 u84 84) 116),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4171 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,(R (R Z5191 u84 84) u127 127),Z795,Z795⟩,⟨Z1893,Z6848,Z1893,Z1893⟩,(R Z2848 u53 53)⟩,⟨⟨Z269,(R Z4551 u127 127),Z269,Z269⟩,⟨Z1023,Z5403,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7023,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4799,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5759,Z1341,Z1341⟩,⟨Z2275,Z7396,Z2275,Z2275⟩,Z3527⟩,⟨⟨Z579,(R Z5066 u84 84),Z579,Z579⟩,⟨(R u1 Z1672 1),Z6102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u117 Z2538 117) 121),Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4270,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z6894,Z1955,Z1955⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z308 7),Z4610,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),Z5458,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2180,Z7155,Z2180,Z2180⟩,Z3352⟩,⟨⟨Z481,Z4874,Z481,Z481⟩,⟨(R Z1392 u92 92),(R Z5801 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7496,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z625,(R Z5088 u84 84),Z625,Z625⟩,⟨(R u100 Z1740 100),Z6246,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2632,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,Z5320,Z899,Z899⟩,⟨(R u7 Z1995 7),Z6919,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1193 32),Z5492,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2224,Z7257,Z2224,Z2224⟩,Z3413⟩,⟨⟨Z518,(R Z4914 u84 84),Z518,Z518⟩,⟨Z1447,(R Z5842 u127 127),Z1447,Z1447⟩,⟨Z2408,Z7655,Z2408,Z2408⟩,Z3696⟩,⟨⟨Z679,(R Z5142 u84 84),Z679,Z679⟩,⟨(R Z1787 u36 36),Z6398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2658,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4367 u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z943,Z5383,Z943,Z943⟩,⟨(R Z2053 u36 36),Z6973,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z369 71),(R Z4758 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R Z5576 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z7291,Z2245,Z2245⟩,Z3458⟩,⟨⟨Z551,(R Z5021 u109 109),Z551,Z551⟩,⟨(R u32 Z1562 32),Z6006,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2472,Z7793,Z2472,Z2472⟩,Z3756⟩,⟨⟨(R u7 Z714 7),(R (R Z5164 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1849 100),Z6749,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u117 Z2764 117),(R Z4127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4183 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z5205,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u117 Z1900 117),Z6875,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2854 117)⟩,⟨⟨Z289,Z4567,Z289,Z289⟩,⟨Z1054,Z5409,Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z7031,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z459,(R Z4812 u127 127),Z459,Z459⟩,⟨(R u28 Z1349 28),Z5777,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2279 100),Z7425,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3564⟩,⟨⟨Z587,(R (R Z5072 u84 84) u127 127),Z587,Z587⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z5276 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1973 u118 118),Z6898,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z315 7),(R Z4619 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5467,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2187,Z7183,Z2187,Z2187⟩,Z3359⟩,⟨⟨Z485,Z4883,Z485,Z485⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5810 u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2386 126),Z7585,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨(R Z650 u109 109),(R (R Z5094 u84 84) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1749 100),Z6302,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u116 Z2643 116),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5334,Z910,Z910⟩,⟨(R u71 Z2010 71),Z6926,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z341 7),Z4702,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5497,Z1224,Z1224⟩,⟨Z2232,Z7264,Z2232,Z2232⟩,Z3425⟩,⟨⟨Z529,(R (R Z4920 u84 84) u127 127),Z529,Z529⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5862 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2426,Z7699,Z2426,Z2426⟩,Z3713⟩,⟨⟨Z685,(R Z5148 u84 84),Z685,Z685⟩,⟨Z1791,Z6518,Z1791,Z1791⟩,(R u116 (R u100 Z2695 100) 116),Z4067⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4391 u109 109),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),Z5388,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2061 100),Z6979,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),(R Z4765 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5715,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,Z7328,Z2252,Z2252⟩,Z3495⟩,⟨⟨Z555,(R Z5029 u109 109),Z555,Z555⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6026,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7845,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R Z5172 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1853 100),Z6775,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4159 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z770 32),(R Z5178 u84 84),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1859 100),Z6813,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4416,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),(R Z5395 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z2069 100),Z7003,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u65 Z418 65),Z4778,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),Z5736,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2264 u36 36),Z7348,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3505⟩,⟨⟨Z564,Z5045,Z564,Z564⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6046,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2500,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z5219,Z811,Z811⟩,⟨Z1928,Z6886,Z1928,Z1928⟩,Z2888⟩,⟨⟨Z294,(R Z4590 u109 109),Z294,Z294⟩,⟨Z1076,Z5421,Z1076,Z1076⟩,⟨Z2136,Z7050,Z2136,Z2136⟩,Z3322⟩,⟨⟨Z470,(R Z4858 u127 127),Z470,Z470⟩,⟨Z1384,(R Z5791 u109 109),Z1384,Z1384⟩,⟨(R u100 Z2285 100),Z7457,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3595⟩,⟨⟨(R Z596 u92 92),(R (R Z5080 u84 84) u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1703 65),Z6154,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u54 Z2579 54),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z5297 u127 127),Z864,Z864⟩,⟨(R u7 Z1981 7),Z6908,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4647 u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5479,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z7218,Z2198,Z2198⟩,Z3382⟩,⟨⟨Z491,Z4892,Z491,Z491⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5821 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2394 126),Z7604,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨Z657,(R (R Z5101 u84 84) u127 127),Z657,Z657⟩,⟨(R u100 Z1754 100),Z6358,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u116 Z2648 116),Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z916 u84 84),Z5371,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2019 71),Z6934,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z362 71),(R Z4733 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5506,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2237,Z7273,Z2237,Z2237⟩,Z3445⟩,⟨⟨(R Z544 u79 79),Z4952,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5962,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7723,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3729⟩,⟨⟨(R Z701 u94 94),(R (R Z5156 u84 84) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1797 100),Z6713,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u116 (R u100 Z2704 100) 116),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4167 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z777 32),(R Z5184 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6835,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2830⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4523 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z5400,Z982,Z982⟩,⟨Z2076,Z7016,Z2076,Z2076⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z427 65),Z4793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5752 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2272,Z7388,Z2272,Z2272⟩,Z3521⟩,⟨⟨Z574,(R Z5062 u84 84),Z574,Z574⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,Z2505,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),Z5265,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u54 Z1940 54),Z6890,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z304 7),Z4598,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z7078,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3333⟩,⟨⟨Z478,Z4866,Z478,Z478⟩,⟨(R Z1389 u92 92),Z5796,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2291,Z7482,Z2291,Z2291⟩,Z3615⟩,⟨⟨Z609,(R Z5085 u84 84),Z609,Z609⟩,⟨Z1729,Z6218,Z1729,Z1729⟩,Z2613,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,Z5310,Z887,Z887⟩,⟨(R u7 Z1990 7),Z6912,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z334,(R Z4670 u127 127),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z5486 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z7239,Z2219,Z2219⟩,Z3388⟩,⟨⟨Z514,(R Z4906 u84 84),Z514,Z514⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5836 u109 109) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2404,Z7629,Z2404,Z2404⟩,Z3690⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5113 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,Z6382,Z1763,Z1763⟩,Z2655,Z4042⟩⟩,⟨⟨⟨Z162,Z4362,Z162,Z162⟩,⟨Z940,Z5379,Z940,Z940⟩,⟨Z2030,Z6945,Z2030,Z2030⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),(R Z4752 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5558 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z7284,Z2241,Z2241⟩,Z3452⟩,⟨⟨Z548,(R Z4965 u127 127),Z548,Z548⟩,⟨(R u32 Z1554 32),Z5982,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2459,Z7778,Z2459,Z2459⟩,Z3741⟩,⟨⟨(R u7 Z707 7),(R Z5160 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),Z6733,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u117 Z2757 117),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z797,(R (R Z5192 u84 84) u127 127),Z797,Z797⟩,⟨(R Z1894 u53 53),Z6852,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2849 u53 53)⟩,⟨⟨Z270,Z4554,Z270,Z270⟩,⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z7024,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z436,Z4807,Z436,Z436⟩,⟨(R u28 Z1343 28),(R Z5761 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2276 100),Z7414,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3533⟩,⟨⟨Z581,(R Z5067 u84 84),Z581,Z581⟩,⟨(R u1 Z1674 1),Z6106,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2541 121),Z3854⟩⟩,⟨⟨⟨Z35,Z4271,Z35,Z35⟩,⟨(R u65 Z845 65),Z5272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,(R Z2928 u118 118)⟩,⟨⟨(R u7 Z309 7),Z4611,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5461,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2183,Z7158,Z2183,Z2183⟩,Z3353⟩,⟨⟨Z482,(R Z4875 u127 127),Z482,Z482⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5805,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7535,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3633⟩,⟨⟨Z631,(R Z5091 u84 84),Z631,Z631⟩,⟨(R u100 Z1741 100),Z6274,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2635 u52 52),Z3967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5321,Z907,Z907⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z338 7),Z4688,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1197 32),(R Z5493 u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2226,Z7258,Z2226,Z2226⟩,Z3417⟩,⟨⟨Z519,(R Z4915 u84 84),Z519,Z519⟩,⟨Z1461,Z5850,Z1461,Z1461⟩,⟨Z2413,Z7656,Z2413,Z2413⟩,Z3707⟩,⟨⟨Z680,(R Z5145 u84 84),Z680,Z680⟩,⟨(R Z1788 u36 36),Z6434,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2659,Z4058⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4368 u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z958,Z5384,Z958,Z958⟩,⟨(R Z2055 u36 36),Z6975,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z370 71),(R Z4759 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z5580 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z7295,Z2246,Z2246⟩,Z3472⟩,⟨⟨(R u28 Z552 28),Z5022,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 Z1563 32),Z6010,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7822,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u7 Z716 7),(R (R Z5166 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6755,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4184 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z806 u79 79),Z5206,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u117 Z1903 117),Z6878,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2863 117)⟩,⟨⟨Z290,Z4582,Z290,Z290⟩,⟨(R u117 Z1056 117),Z5410,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),Z7035,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z460,(R Z4825 u127 127),Z460,Z460⟩,⟨(R u28 Z1350 28),Z5780,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2281,Z7437,Z2281,Z2281⟩,Z3581⟩,⟨⟨Z590,(R Z5073 u84 84),Z590,Z590⟩,⟨(R u65 Z1695 65),Z6122,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5279,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u118 118),Z6900,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z316 7),(R Z4623 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z7193,Z2188,Z2188⟩,Z3372⟩,⟨⟨Z486,Z4886,Z486,Z486⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5814,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2388 126),Z7587,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5095 u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u100 Z1750 100),Z6318,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u116 Z2644 116),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z911 u84 84),Z5337,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2012 71),Z6927,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018⟩,⟨⟨(R u7 Z342 7),Z4703,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5498 u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2233,Z7265,Z2233,Z2233⟩,Z3427⟩,⟨⟨Z535,Z4935,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5867 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,Z7701,Z2427,Z2427⟩,Z3716⟩,⟨⟨Z687,(R Z5150 u84 84),Z687,Z687⟩,⟨(R u100 Z1792 100),Z6586,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 Z2697 116),Z4068⟩⟩,⟨⟨⟨Z194,(R Z4392 u109 109),Z194,Z194⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5389 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u100 Z2062 100),Z6981,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3071⟩,⟨⟨(R u1 Z392 1),(R Z4766 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5722,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z7338,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u28 Z556 28),(R (R Z5035 u109 109) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z6030,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2485,Z7850,Z2485,Z2485⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5173 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6784,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R u117 Z2771 117) u125 125),(R Z4135 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4162 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z5180 u84 84),Z771,Z771⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6814,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4419 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R (R Z5396 u109 109) u127 127),Z976,Z976⟩,⟨Z2070,Z7005,Z2070,Z2070⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z421 65),Z4781,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5740,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z7350,Z2269,Z2269⟩,Z3506⟩,⟨⟨(R u28 Z565 28),(R Z5055 u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1614 32),Z6050,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2501,Z3822⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4223 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,(R u54 Z2894 54)⟩,⟨⟨Z295,(R Z4591 u109 109),Z295,Z295⟩,⟨Z1077,Z5422,Z1077,Z1077⟩,⟨Z2145,Z7059,Z2145,Z2145⟩,Z3323⟩,⟨⟨Z472,Z4859,Z472,Z472⟩,⟨Z1385,(R Z5793 u109 109),Z1385,Z1385⟩,⟨(R u100 Z2286 100),Z7458,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3596⟩,⟨⟨(R Z597 u92 92),(R Z5081 u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1704 65),Z6174,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2584 u52 52) u58 58),Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,Z5300,Z877,Z877⟩,⟨(R u7 Z1984 7),Z6909,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z326 71),Z4651,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5480 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z7223,Z2207,Z2207⟩,Z3384⟩,⟨⟨Z493,Z4901,Z493,Z493⟩,⟨(R u28 Z1409 28),(R Z5826 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2396 u109 109),Z7615,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3665⟩,⟨⟨Z663,(R Z5108 u84 84),Z663,Z663⟩,⟨Z1755,Z6370,Z1755,Z1755⟩,(R u116 Z2649 116),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4358,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z5373,Z917,Z917⟩,⟨(R u71 Z2021 71),Z6937,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z363 71),Z4745,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5507 u127 127),Z1235,Z1235⟩,⟨Z2238,Z7274,Z2238,Z2238⟩,Z3446⟩,⟨⟨(R Z545 u79 79),Z4960,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5970,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7727,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3733⟩,⟨⟨(R Z702 u94 94),(R (R Z5157 u84 84) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1799 100),Z6725,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 (R u100 Z2706 100) 116),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4168 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z778 32),(R Z5185 u84 84),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1866 100),Z6836,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2834⟩,⟨⟨Z247,Z4527,Z247,Z247⟩,⟨(R u28 Z984 28),Z5401,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2080,Z7019,Z2080,Z2080⟩,Z3231⟩,⟨⟨(R u65 Z428 65),Z4796,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z5753 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2273 100),Z7389,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3524⟩,⟨⟨Z576,(R Z5063 u84 84),Z576,Z576⟩,⟨(R u1 Z1663 1),Z6086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2506,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z6892,Z1951,Z1951⟩,Z2913⟩,⟨⟨(R u7 Z305 7),Z4599,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,Z5428,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z7109,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3341⟩,⟨⟨Z479,(R Z4868 u109 109),Z479,Z479⟩,⟨(R Z1390 u92 92),Z5799,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2310,Z7483,Z2310,Z2310⟩,Z3618⟩,⟨⟨Z615,(R Z5086 u84 84),Z615,Z615⟩,⟨(R Z1735 u36 36),Z6234,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2626,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R Z5312 u127 127),Z895,Z895⟩,⟨(R u7 Z1992 7),Z6916,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z335 7),(R Z4671 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5488,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z7243,Z2220,Z2220⟩,Z3390⟩,⟨⟨Z515,(R Z4911 u84 84),Z515,Z515⟩,⟨(R u28 Z1414 28),Z5840,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2406,Z7631,Z2406,Z2406⟩,Z3691⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5114 u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,Z2656,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4364,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z941,Z5380,Z941,Z941⟩,⟨Z2044,Z6965,Z2044,Z2044⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),(R Z4753 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R Z5571 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z7286,Z2242,Z2242⟩,Z3454⟩,⟨⟨(R u28 Z549 28),(R Z4978 u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 Z1557 32),Z5998,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2461,Z7781,Z2461,Z2461⟩,Z3750⟩,⟨⟨(R u7 Z710 7),(R Z5162 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1846 100),Z6739,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u117 Z2758 117),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4178 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z5197,Z799,Z799⟩,⟨(R Z1895 u53 53),Z6866,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2851 u53 53)⟩,⟨⟨Z271,Z4555,Z271,Z271⟩,⟨(R Z1046 u53 53),Z5406,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2095 57),Z7026,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3301 126)⟩,⟨⟨Z440,Z4810,Z440,Z440⟩,⟨(R u28 Z1346 28),Z5768,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2277 100),Z7419,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3547⟩,⟨⟨Z583,(R Z5070 u84 84),Z583,Z583⟩,⟨(R u65 Z1689 65),Z6110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),Z3858⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5274,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6896,Z1963,Z1963⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z310 7),Z4614,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5462,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2185,Z7163,Z2185,Z2185⟩,Z3355⟩,⟨⟨Z483,(R Z4876 u109 109),Z483,Z483⟩,⟨(R u28 Z1397 28),(R Z5806 u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7579,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5092 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1743,Z6278,Z1743,Z1743⟩,(R u116 Z2640 116),(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4339 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5324,Z908,Z908⟩,⟨(R u7 Z1997 7),Z6923,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4691 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1200 32),Z5494,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2228,Z7261,Z2228,Z2228⟩,Z3422⟩,⟨⟨Z522,(R Z4918 u84 84),Z522,Z522⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5851 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z7657,Z2423,Z2423⟩,Z3708⟩,⟨⟨Z682,(R Z5146 u84 84),Z682,Z682⟩,⟨(R Z1789 u36 36),Z6474,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2665,Z4063⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4379,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z964 u84 84) u87 87),Z5385,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u100 Z2057 100),Z6976,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z3058 121)⟩,⟨⟨Z386,(R Z4761 u84 84),Z386,Z386⟩,⟨(R u121 Z1274 121),(R Z5586 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z7298,Z2248,Z2248⟩,Z3489⟩,⟨⟨Z553,Z5027,Z553,Z553⟩,⟨Z1566,Z6014,Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),Z7827,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u7 Z719 7),(R (R Z5169 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1851 100),Z6760,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4186 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z5211,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1919 u109 109),Z6880,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨Z291,Z4584,Z291,Z291⟩,⟨(R u117 Z1058 117),Z5415,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2123 121),Z7038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3317⟩,⟨⟨Z461,Z4849,Z461,Z461⟩,⟨Z1358,Z5786,Z1358,Z1358⟩,⟨(R u100 Z2282 100),Z7439,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3585⟩,⟨⟨(R Z593 u92 92),(R Z5077 u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1698 65),Z6134,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4291,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),Z5283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),Z6902,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z317 7),(R Z4627 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z7195,Z2189,Z2189⟩,Z3373⟩,⟨⟨Z487,Z4887,Z487,Z487⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5815 u127 127),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2390 126),Z7597,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩,⟨⟨Z652,(R Z5096 u84 84),Z652,Z652⟩,⟨(R u100 Z1751 100),Z6330,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u116 Z2645 116),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4344,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z912 u84 84),Z5338,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2013 71),Z6929,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z343 7),Z4722,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5500,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2234,Z7266,Z2234,Z2234⟩,Z3428⟩,⟨⟨(R Z540 u79 79),Z4946,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,(R Z5868 u127 127),Z1487,Z1487⟩,⟨Z2432,Z7702,Z2432,Z2432⟩,Z3718⟩,⟨⟨Z689,(R Z5151 u84 84),Z689,Z689⟩,⟨(R u100 Z1793 100),Z6610,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 (R u100 Z2698 100) 116),Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u87 87),(R Z5390 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2064,Z6985,Z2064,Z2064⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4767 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5730 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z7339,Z2255,Z2255⟩,Z3500⟩,⟨⟨(R u28 Z558 28),Z5036,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z6034,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,Z2487,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5175 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1855 100),Z6789,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4146 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24804 ok24804)
