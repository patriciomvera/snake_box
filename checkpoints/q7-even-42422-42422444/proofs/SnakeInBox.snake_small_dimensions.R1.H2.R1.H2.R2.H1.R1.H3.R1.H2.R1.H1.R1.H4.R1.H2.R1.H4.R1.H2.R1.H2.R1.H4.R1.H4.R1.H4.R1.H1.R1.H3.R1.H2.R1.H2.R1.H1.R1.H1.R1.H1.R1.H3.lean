import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 1071971067906097172) (lf 57349)) (node (lf 1026919682161262724) (lf 85770363600924) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 7517061174) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 900818886352863243) (lf 792723697592205344) (lf 106507)) (node (lf 3288719403) (lf 116555346772008) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1116998268758130752) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 6125057697579801018376) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675923) (lf 1008923973335646294) (lf 8781415882289246978086) (lf 1543675923)) (node (lf 31339772813353) (lf 954857686519414828) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854716114) (lf 8486511196778003169364) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3227907) (lf 6124994649384040972300) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 7822230220953321111580) (lf 7969885257028256448574) (lf 18143888236557)) (node (lf 4765294659) (lf 98963563561012) (lf 4765294659) (lf 4765294659)) (node (lf 136904298930389) (lf 8456634474) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391797) (lf 855768595756695572) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 123154362793995) (lf 6125057705276382412822) (lf 1335431)) (node (lf 1035923583015338118) (lf 900818886352863272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 7527172404258653405242) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 6789032397843495747592) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 117656804573238) (lf 936845484885409824) (lf 112710479126669)) (node (lf 12819226791) (lf 1117018059967332392) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 9150548940839411433544) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 8781397851398063046664) (lf 2023603) (lf 2023603))) (node (node (lf 3691241495) (lf 123154363039840) (lf 7674737338654227218470) (lf 3691241495)) (node (lf 8120705081) (lf 1035922479812231212) (lf 8120705081) (lf 8120705081)) (node (lf 122610110882003) (lf 8412724221582542372950) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211535) (lf 747674506507845644) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1116978477548355612) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 954868679756480566) (lf 46734412161093) (lf 46734412161093)) (node (lf 120960373571738) (lf 134699569807372) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162439) (lf 122052099178516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 94560953106443) (lf 7231916392896497319958) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 126450682740776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1035930176393625658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 972852292208459784) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 105562176880704) (lf 936857579513495584) (lf 1302673)) (node (lf 97318457409680) (lf 7896017206044386557996) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 109959619362888) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798679) (lf 7969849198544423469064) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825393673) (lf 136348502524016) (lf 8781505959779352690736) (lf 3825393673)) (node (lf 105015911211163) (lf 8486340042399976734772) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 117656200757334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 900805694897848348) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1026932871938015286) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658228184424395685918) (lf 1103483073842315286) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211601) (lf 882796790993436692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 7969885235038023893014) (lf 1122439)) (node (lf 1351104630041640972) (lf 918844280247222312) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 954868681635692608) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8191029983444245594120) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 112157300195339) (lf 7969786163542802956324) (lf 3288473613)) (node (lf 11363446580124630417428) (lf 9150422824656682041388) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761491) (lf 1026932872743518284) (lf 1761491) (lf 1761491)) (node (lf 16376496348) (lf 693631310173995020) (lf 16376496348) (lf 16376496348))) (node (node (lf 1269787) (lf 1026906483658653724) (lf 7674737348549831868472) (lf 1269787)) (node (lf 105565935583390) (lf 954862084163272756) (lf 105565935583390) (lf 105565935583390)) (node (lf 66526963769429) (lf 1117015861346893920) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408169) (lf 738672804676943892) (lf 3408169) (lf 3408169))) (node (node (lf 29140078370853) (lf 9150548916650155622428) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 117655261069366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212113) (lf 1103483074916057126) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391845) (lf 999900278654697492) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 7010456384819777716246) (lf 286731)) (node (lf 30239724216359) (lf 864785690750451752) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 8456634422) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848542244) (lf 1103512763877933126) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155211) (lf 963869282075574283) (lf 972867685371379744) (lf 1155211)) (node (lf 3154468903) (lf 1008923970718318632) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 918844282663174216) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 7305649318299359805448) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013723795) (lf 117655261069323) (lf 7231952430489609371686) (lf 12013723795)) (node (lf 4362543159) (lf 8412679162496524402732) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 8486529211176512684116) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 7969669056758351577100) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 810733701947621404) (lf 8191327250706466537534) (lf 1279038238836817932)) (node (lf 6644359235) (lf 1116991672091082804) (lf 6644359235) (lf 6644359235)) (node (lf 1117015867454570708) (lf 134699301371912) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522869) (lf 972862187813158932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 85765531074571) (lf 7010501420816051503126) (lf 1597579)) (node (lf 31339370061863) (lf 1008905279020367912) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399365) (lf 9150503897146556252218) (lf 14027399365) (lf 14027399365)) (node (lf 13208400242012121219142) (lf 693629111150739464) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552966797) (lf 123151745204235) (lf 891813885987192864) (lf 112711552966797)) (node (lf 35737416605737) (lf 126452293746728) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 1008916275210747976) (lf 62127843418185) (lf 62127843418185)) (node (lf 1108019663920054450) (lf 6789194527430081380360) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118208171532435) (lf 125353654616164) (lf 8191327237512327004198) (lf 118208171532435)) (node (lf 136352328261812) (lf 94566456623148) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804653084887) (lf 9150593984532266614870) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326223) (lf 882782497342226444) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 7896044218846057807900) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1035933474257109046) (lf 55531042021381) (lf 55531042021381)) (node (lf 1810637) (lf 1103490769752735756) (lf 1810637) (lf 1810637)) (node (lf 3293511) (lf 792723697592205332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 105562176487464) (lf 7010591492808599076886) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 864793387331960872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1116994970223247418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15504023753) (lf 675614713043927048) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433739) (lf 954873081225707592) (lf 1071975465952673824) (lf 1433739)) (node (lf 3691421747) (lf 810742499382820908) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 7896161338824648720460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 7969876220142187741192) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475605) (lf 8456634379) (lf 7231979461982978293816) (lf 3825475605)) (node (lf 102816283967642) (lf 864790092018352180) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798002144061472918) (lf 8486529217773582450784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 7674638245168773726220) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 9150503880653881835548) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 112158642372662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025162959) (lf 134702522892320) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 792726996127137812) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 918828891043889196) (lf 8781623039076013375510) (lf 1122313)) (node (lf 130304007577771) (lf 109958679560232) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 8412724209487914467392) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929895) (lf 7010456377123196321800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 112158642372619) (lf 7969822192339821985828) (lf 5435957257)) (node (lf 1098979476296319140) (lf 8412580083304722071596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728659) (lf 1035940072937799756) (lf 1728659) (lf 1728659)) (node (lf 1040505) (lf 765688905285664780) (lf 1040505) (lf 1040505))) (node (node (lf 10404224882845061103626) (lf 6641602571436743295004) (lf 8781560007372927746104) (lf 10404224882845061103626)) (node (lf 1581121) (lf 8412679166894570913844) (lf 1581121) (lf 1581121)) (node (lf 8120901717) (lf 125351842627684) (lf 8120901717) (lf 8120901717)) (node (lf 3309867) (lf 828744798566531092) (lf 3309867) (lf 3309867))) (node (node (lf 88253503491431971867082756) (lf 1008892085954936860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1035951066443415606) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709958095064) (lf 1103496269055787046) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539301) (lf 936853181466918932) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 828744798566613014) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1008900880973791272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039078920) (lf 7822284280641524072506) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676963) (lf 630578715964833800) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155085) (lf 98963563118603) (lf 828753594659684384) (lf 1155085)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8265096218100487585864) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 8781388844198808289288) (lf 811091) (lf 811091))) (node (node (lf 945853788618670227) (lf 117657073336406) (lf 7969822193439333613606) (lf 945853788618670227)) (node (lf 8120639543) (lf 9150548925446248644652) (lf 8120639543) (lf 8120639543)) (node (lf 52232775720983) (lf 1035944469642133588) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 6789095450437302304780) (lf 3293449) (lf 3293449))) (node (node (lf 120956816408716) (lf 837755296490635292) (lf 7969930296323065118788) (lf 120956816408716)) (node (lf 15235326147) (lf 963872580610506806) (lf 15235326147) (lf 15235326147)) (node (lf 14967087307) (lf 1103473177297993736) (lf 14967087307) (lf 14967087307)) (node (lf 3359035) (lf 96760244731924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 900805692213133323) (lf 7231871356900223533078) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 98964502642728) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 954865384040333370) (lf 13490495625) (lf 13490495625)) (node (lf 15504007367) (lf 765686706262409224) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046286980976582794) (lf 136348770959414) (lf 1071957873766367264) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 136347495825448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553310987325458780586000) (lf 1026930673720262728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 7305739390291907379208) (lf 2007221) (lf 2007221))) (node (node (lf 117658348609670) (lf 126453166194790) (lf 7969786166841337839658) (lf 117658348609670)) (node (lf 1531963) (lf 954862082686631988) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 1026938370301657174) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408153) (lf 972854491231813644) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 7822284264148849655836) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 105561572507702) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101304989) (lf 134701314785300) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 891802890870751252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 112155286634507) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 837765199679471754) (lf 918839882200645672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 15436906696) (lf 6493929528659879837704) (lf 15436906696) (lf 15436906696))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 7969741127546529169444) (lf 1695879)) (node (lf 12148170915) (lf 963864884029079596) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 8265105227498765598796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264353848) (lf 8781541966586139164680) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5973155861) (lf 136347898544139) (lf 8191210153817619808312) (lf 5973155861)) (node (lf 69823350956091) (lf 8412616116499787612212) (lf 69823350956091) (lf 69823350956091)) (node (lf 48934106603593) (lf 1035951066711900256) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260709) (lf 7231952416195958210572) (lf 3260709) (lf 3260709))) (node (node (lf 15235063971) (lf 954848890023739420) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 116555346772022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926440472734) (lf 1103483074781839396) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 882802288551657492) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899282953) (lf 94565113888779) (lf 828746997589868570) (lf 4899282953)) (node (lf 130304007577741) (lf 1008918473160097832) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 8486529200181396406336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 828737101985218568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 1008922874092453972) (lf 8781505953182282924068) (lf 9731940489)) (node (lf 30239992635415) (lf 864785694911365164) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522516036) (lf 8265105231896812109908) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991345) (lf 882782497342128140) (lf 991345) (lf 991345))) (node (node (lf 102814874558611) (lf 8412490002516081475612) (lf 8191327247407931654200) (lf 102814874558611)) (node (lf 35737953509409) (lf 8412724202890844700724) (lf 35737953509409) (lf 35737953509409)) (node (lf 8120901705) (lf 1117018060370149476) (lf 8120901705) (lf 8120901705)) (node (lf 3457325) (lf 936831191234035732) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436579) (lf 1026906484061798428) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 123153758814262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3457383) (lf 909834881834975252) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 936831191234117654) (lf 1204357)) (node (lf 95668720124038) (lf 1116987273641295912) (lf 95668720124038) (lf 95668720124038)) (node (lf 110514274869385) (lf 8486367067296275890234) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 105562176487478) (lf 1071950177184858144) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 954873080621727816) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 7305658325498614562824) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 123152819290123) (lf 7305793449980110340134) (lf 46732801187861)) (node (lf 66524279119913) (lf 9150593961442522431532) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426780905495) (lf 1117009263874359380) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 1008892084880850972) (lf 7969930297422576746566) (lf 2214846491)) (node (lf 14161633475) (lf 102262098051126) (lf 14161633475) (lf 14161633475)) (node (lf 14966939803) (lf 1103490769484300296) (lf 14966939803) (lf 14966939803)) (node (lf 3350935) (lf 108856349032468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 6494019608349008805910) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 116553870131240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14564270217) (lf 1008908579568877626) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 882780298318872584) (lf 16040911015) (lf 16040911015))) (node (node (lf 385031) (lf 1008908580441292858) (lf 999903577189629984) (lf 385031)) (node (lf 106114751783085) (lf 6862999537914772619308) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 1035937872975020104) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 8781478916191355863048) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877333) (lf 7517061131) (lf 7305739412282139934768) (lf 5972877333)) (node (lf 1414164371814629402) (lf 98963563135028) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804653068487) (lf 1035945569556414550) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244315) (lf 6789149493632830849036) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777233) (lf 864776898818342940) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 1117002666804314166) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 134703462531092) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 1071946878649925652) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 8781505945485701529622) (lf 73735)) (node (lf 24741897609229) (lf 1035933474257109032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 8486421113790339317824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098538) (lf 7305586267904576503816) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 109958679560203) (lf 7969759141945038684196) (lf 7600842271574581133446)) (node (lf 837768498751226002) (lf 1116987273641377836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430150867) (lf 9150548943038434689100) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 8781587002582412951560) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5973155849) (lf 85765531172892) (lf 7674728341350577111096) (lf 5973155849)) (node (lf 106115691405487) (lf 918833287546896436) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288983) (lf 1117015860944126048) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 7969849200743446724620) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1008923970718318646) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 1103500666968145956) (lf 6510338129) (lf 6510338129)) (node (lf 3318163) (lf 882806686598234132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 98965106638900) (lf 936833390257373210) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 963886874261880872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 1035933474928508992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 909801896485847048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 116555749425163) (lf 7969930278730879074340) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 8265060173910305767468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237843) (lf 963886876006727764) (lf 121510599237843) (lf 121510599237843)) (node (lf 925761) (lf 972854491231715340) (lf 925761) (lf 925761))) (node (node (lf 12550660251) (lf 774704906270769180) (lf 7674728344649111994430) (lf 12550660251)) (node (lf 12953567408) (lf 9150611980239078457396) (lf 12953567408) (lf 12953567408)) (node (lf 123709622509769) (lf 1117019159479058534) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211569) (lf 738675003700232212) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436549) (lf 1035913683719208988) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 125352782102582) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 1103512762401538096) (lf 15504023779) (lf 15504023779)) (node (lf 3457387) (lf 972886377069330452) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 999917870841004052) (lf 286725)) (node (lf 1026919682631049348) (lf 1116978477951549468) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964745) (lf 136347495776310) (lf 48933166964745) (lf 48933166964745)) (node (lf 1035953273856082082) (lf 1103496271069052996) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 221195) (lf 918833285130780683) (lf 828752495148040224) (lf 221195)) (node (lf 3288719399) (lf 116555749425192) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 105561572900928) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 6272631650169745866760) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 6789194543922755797030) (lf 1812111379)) (node (lf 3825655861) (lf 9150539918246993887276) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 1008922872280514644) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 7896017197248293535772) (lf 8781541996272953114686) (lf 15944730714125)) (node (lf 5033730115) (lf 98964503085108) (lf 5033730115) (lf 5033730115)) (node (lf 136903762026697) (lf 136347898544234) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424565) (lf 882790193923571732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 85771235426332) (lf 6272631657866327261206) (lf 1597575)) (node (lf 26940786663461) (lf 918833285130780712) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 900822187572265018) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 117653515976715) (lf 972874282441244704) (lf 112711552868493)) (node (lf 16040452263) (lf 125352782102568) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 963880279876485192) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6494019600652427411464) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 123154631475296) (lf 7969885243834116915238) (lf 5838725143)) (node (lf 8120639529) (lf 94565517049900) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 8486511197877514797142) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 792710503452639244) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 85770363125788) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 963875879145439286) (lf 55530505183301) (lf 55530505183301)) (node (lf 122059885199514) (lf 1103473177566429196) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211591) (lf 130849265942548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 98965106622504) (lf 7305703369191469744150) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 7516635176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 9150620990736868098106) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941351) (lf 999873890375335944) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 105560632983563) (lf 972886377069330464) (lf 1433745)) (node (lf 105564995960976) (lf 8264952087519248678956) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 1117002666804641864) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 8781505937789120135176) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972877321) (lf 136347495825419) (lf 7969930285327948841008) (lf 5972877321)) (node (lf 104466155454634) (lf 837768495193604148) (lf 104466155454634) (lf 104466155454634)) (node (lf 8191327264458147414166) (lf 1117010363386036310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440925) (lf 7969759128750899150860) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 9150485866255372320796) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1035940071326974006) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 1103489670912180246) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 891803990382395412) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 9060614184) (lf 7969930271034297679894) (lf 1237127)) (node (lf 1351106279510409228) (lf 954873077803057192) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510062301381) (lf 954868682575216704) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 8781325793804024987656) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 112159246647372) (lf 7010591500505180471332) (lf 5435957261)) (node (lf 1387137825643986964) (lf 837764097147093036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 76967961591820) (lf 8523604031) (lf 8523604031))) (node (node (lf 32437673631771) (lf 1035913683047612444) (lf 7969885253729721565240) (lf 32437673631771)) (node (lf 864796144299262110) (lf 954862084565925940) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288981) (lf 1035953265735155812) (lf 6510288981) (lf 6510288981)) (node (lf 3457321) (lf 747680004065902612) (lf 3457321) (lf 3457321))) (node (node (lf 55528357437477) (lf 963856090620674076) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497987) (lf 1117010363385823286) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025179345) (lf 1103489671985922086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424613) (lf 1071957873766367252) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 738672804677025814) (lf 548875)) (node (lf 56628003282983) (lf 918828887084204072) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852041) (lf 136347898544182) (lf 48933703852041) (lf 48933703852041)) (node (lf 1603336999258325028) (lf 1103496271471706186) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 963869285632622644) (lf 999889283538255904) (lf 1269899)) (node (lf 4228243499) (lf 117655261069352) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7674584199774221926408) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 7305739406784581795878) (lf 14161207443)) (node (lf 66524816023607) (lf 8486466138791496826924) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106587207) (lf 1026937270790029396) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 810733702350274588) (lf 8781623061066245931070) (lf 1279039888305586188)) (node (lf 13356277955) (lf 900822184887795766) (lf 13356277955) (lf 13356277955)) (node (lf 1117012018962530504) (lf 1103464381204840456) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3359031) (lf 90162369658900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 85771235541020) (lf 7231862349700968775702) (lf 1335443)) (node (lf 26940786663433) (lf 1035926877187244072) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 918836587021303866) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012121219110) (lf 74768938336264) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 123154631229494) (lf 936849882931986464) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 7517061160) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 9150593976835685220424) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 7969786148149640167432) (lf 2040053) (lf 2040053))) (node (node (lf 86871553228934) (lf 1117018060974129252) (lf 8781623047872106397734) (lf 86871553228934)) (node (lf 16644513972) (lf 1116987274044571692) (lf 16644513972) (lf 16644513972)) (node (lf 122610110881943) (lf 1008923972731666518) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277077) (lf 891789696731185164) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 837755300114546716) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 105560230330422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810589) (lf 1103496267310956556) (lf 1810589) (lf 1810589)) (node (lf 3342663) (lf 828752495148040212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 109960223064104) (lf 7231952421693516349462) (lf 11074084997)) (node (lf 783720904639398026) (lf 102262098051112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 102263038017594) (lf 1679437) (lf 1679437)) (node (lf 16711999689) (lf 6051207670890045292552) (lf 16711999689) (lf 16711999689))) (node (node (lf 1695883) (lf 963880277192015879) (lf 6494001601647080685604) (lf 1695883)) (node (lf 3959857203) (lf 837764092583657516) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 8412670172889455689804) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 7674737322161552801800) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959253) (lf 9329164400) (lf 7305766438277950718008) (lf 5972959253)) (node (lf 855786745484361882) (lf 9150449850652492824628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798001593970114710) (lf 1026943867859796064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 7969786150348663422988) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 7896161312436369653788) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 963886874261880886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 134703462531104) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 936842186350477332) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2751537157) (lf 918828887084204043) (lf 738675003700281370) (lf 2751537157)) (node (lf 95119232770189) (lf 1117002666804314152) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8486511185782886891584) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574827) (lf 738665108095631368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 963886877550231636) (lf 8191183121224739258404) (lf 3288604689)) (node (lf 134152768102578) (lf 8486367059599694495788) (lf 134152768102578) (lf 134152768102578)) (node (lf 1744981) (lf 1117004865827897420) (lf 1744981) (lf 1744981)) (node (lf 1040497) (lf 792710503452540940) (lf 1040497) (lf 1040497))) (node (node (lf 87421711769747) (lf 7822194192156302082076) (lf 7969930289725995352120) (lf 87421711769747)) (node (lf 35738356228145) (lf 8486466143189543338036) (lf 35738356228145) (lf 35738356228145)) (node (lf 66526963769417) (lf 125352782151780) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375405) (lf 855766396733407252) (lf 3375405) (lf 3375405))) (node (node (lf 88255274378863047984037892) (lf 9150593952646429409308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 123152416636982) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095056) (lf 1103512761730449446) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359079) (lf 972881979022753812) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 855766396733489174) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1026915279751708712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 7896071256936496496698) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789637) (lf 5534653800828964536328) (lf 15369789637) (lf 15369789637))) (node (node (lf 42334217805837) (lf 98965107228724) (lf 891803990382395424) (lf 42334217805837)) (node (lf 11879702699) (lf 1035951066443415592) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 954873079279550536) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059))) (node (node (lf 3557007381) (lf 1035951068658057312) (lf 8191183122324250886182) (lf 3557007381)) (node (lf 35737953542185) (lf 8412724198492798189612) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 1035944470044786772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217))) (node (node (lf 120956816408716) (lf 864776894657511452) (lf 8191291225207982391364) (lf 120956816408716)) (node (lf 13624729795) (lf 1008908577555300406) (lf 13624729795) (lf 13624729795)) (node (lf 14967087259) (lf 1103478674856214536) (lf 14967087259) (lf 14967087259)) (node (lf 3391803) (lf 101158828113940) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 918820090991050763) (lf 7305658333195195957270) (lf 1089541)) (node (lf 31338833158153) (lf 102258474139688) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564335817) (lf 9150548933142830039098) (lf 14564335817) (lf 14564335817)) (node (lf 15504007335) (lf 792708304429285384) (lf 15504007335) (lf 15504007335))) (node (node (lf 7527046286980775231620) (lf 8456159243) (lf 882809985133166624) (lf 7527046286980775231620)) (node (lf 91882494582086001678942224) (lf 8456634408) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 9150611991234194735176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 7674674271766769500168) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780949) (lf 126452897808486) (lf 7305739408983605051434) (lf 2214780949)) (node (lf 34638576115755) (lf 963869282075590708) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490073) (lf 6789140486433576091660) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 8412580074508629049372) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1008916274136809526) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832804045) (lf 134701985955860) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 936838887815544852) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 116557292929064) (lf 8191183113528157863958) (lf 13221798021)) (node (lf 1417261) (lf 963875879145439272) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 900825486107148352) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644882632) (lf 6789077433839769534472) (lf 16644882632) (lf 16644882632))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 8191102056431446442020) (lf 1433759)) (node (lf 12148170899) (lf 1008900880973873196) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8486466156383682871372) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 7969903241739952013320) (lf 16712130777) (lf 16712130777))) (node (node (lf 3825475593) (lf 136348771008632) (lf 8781505964177399201848) (lf 3825475593)) (node (lf 69823350956087) (lf 900818889037381684) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426882133) (lf 1035951067114553440) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 7305739392490930634764) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 954848890426392604) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 116555749425206) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 1103489671851704356) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 936845484885409812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605864921497911300) (lf 94565516541963) (lf 855768595756744730) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1026932871938015272) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1026926275673751616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332299202606) (lf 855758700152094728) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 7969876235535350530084) (lf 11879456909)) (node (lf 34638307581975) (lf 7822320301741961707564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 8412679184486756958292) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991329) (lf 891789696731086860) (lf 991329) (lf 991329))) (node (node (lf 10537361555) (lf 774704904928591900) (lf 8781623057767711047736) (lf 10537361555)) (node (lf 106115691389105) (lf 1008905280094470196) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509781) (lf 126451354255462) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506477) (lf 972859988789870612) (lf 3506477) (lf 3506477))) (node (node (lf 99517413499013) (lf 1026906484464451612) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093574) (lf 1035953265466703926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (node (lf 3359083) (lf 936856480001851412) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 972859988789952534) (lf 1335429)) (node (lf 1035923583015338118) (lf 94566456066088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 864793390150582330) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 6124949611188743929864) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098442) (lf 109960223064118) (lf 828759092217905184) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 123153758814248) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 8265105225299742343240) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7674593206973476683784) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371454885892) (lf 1117015861950873696) (lf 7674728331454972461094) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 1026915280557473836) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 1117009263874408532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7674539165976971395084) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 1026906483658768412) (lf 8781587036667273412678) (lf 2214846487)) (node (lf 15235375299) (lf 1116994970222805046) (lf 15235375299) (lf 15235375299)) (node (lf 122060556353738) (lf 1103492968507588616) (lf 122060556353738) (lf 122060556353738)) (node (lf 3547567) (lf 111055640723476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 1008892084880637963) (lf 7969759134248457289750) (lf 4630585349)) (node (lf 10920724719606218129416) (lf 117653515976744) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7969930299079227113608) (lf 1026922977138868282) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 891787497707831304) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 936856480001851424) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 1035937873914544200) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 7231979435594699227144) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214780937) (lf 136347495776267) (lf 7969822198936891752496) (lf 2214780937)) (node (lf 1414162721943142426) (lf 98964502659124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609976533143) (lf 1035945570495938646) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 6510092321) (lf 7527172387765978988572) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 109959619084342) (lf 125908377215173) (lf 125908377215173)) (node (lf 69825498701911) (lf 134704133701652) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457357) (lf 792724797103849492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 123151745089547) (lf 7674728322658879438870) (lf 188423)) (node (lf 26941055082509) (lf 105560632983592) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 918839884616663104) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545428901930) (lf 7453160220494521352200) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 109960223506504) (lf 8781415881189735350308) (lf 1187857)) (node (lf 1482805) (lf 94566456148012) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 8412724216084984234060) (lf 1745107) (lf 1745107)) (node (lf 2007277) (lf 8191327221019652587528) (lf 2007277) (lf 2007277))) (node (node (lf 10330573028833030750228) (lf 864776894657396764) (lf 7969876246530466807864) (lf 10330573028833030750228)) (node (lf 106115691405471) (lf 7896161325630509187124) (lf 106115691405471) (lf 106115691405471)) (node (lf 5973401673) (lf 123153758896224) (lf 5973401673) (lf 5973401673)) (node (lf 3260711) (lf 8781623033578455236620) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 8412679153700431380508) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1026938369496236086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 1103512761596231716) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342687) (lf 891813885987192852) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960357789828) (lf 98965375074356) (lf 972862187813208090) (lf 109960357789828)) (node (lf 1062944631225090188) (lf 1008922871206674472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 1035933475868033088) (lf 1695823) (lf 1695823)) (node (lf 16040706222) (lf 936823494652723208) (lf 16040706222) (lf 16040706222))) (node (node (lf 14027202705) (lf 1117009264881107028) (lf 8191327236412815376420) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 918828889500385324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 794689) (lf 999876089398591500) (lf 794689) (lf 794689))) (node (node (lf 6862900449933387776138) (lf 810733698457960476) (lf 7969876249829001691198) (lf 6862900449933387776138)) (node (lf 106115624272048) (lf 1026919679543509044) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930391) (lf 126452293828710) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244337) (lf 747682203089190932) (lf 3244337) (lf 3244337))) (node (node (lf 810742502000967812) (lf 1035913684658733084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 126450951569462) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789635) (lf 1103489673193881656) (lf 15369789635) (lf 15369789635)) (node (lf 3506539) (lf 936859778536783892) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 1071975465952673812) (lf 548869)) (node (lf 30239321546787) (lf 94561624227880) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 8456585270) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 1103512763743715396) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 954862086377865268) (lf 855774093314916384) (lf 352267)) (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1116998269160849472) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 6493992579054663139336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 117655261069319) (lf 7969786164642314584102) (lf 3422724115)) (node (lf 66524279136309) (lf 954857687458938924) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364932) (lf 9150593983432754987092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 8412526031313100505116) (lf 7969930293024530235454) (lf 18143888187405)) (node (lf 5033746499) (lf 1116991671688364084) (lf 5033746499) (lf 5033746499)) (node (lf 136904298930377) (lf 136347898544240) (lf 136904298930377) (lf 136904298930377)) (node (lf 3473717) (lf 891797393312530452) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 810733698323546123) (lf 6493992586751244533782) (lf 1204363)) (node (lf 31338833174565) (lf 954862082686615592) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 900822188511789114) (lf 13490512009) (lf 13490512009)) (node (lf 56631493189671) (lf 7969624018563054534664) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293049477) (lf 117657073008694) (lf 855785088431357984) (lf 95118293049477)) (node (lf 16040583343) (lf 126450951569448) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8486511190180933402696) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6789167505832317108232) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 125351439925259) (lf 7969903258232626429990) (lf 5838921751)) (node (lf 136902151184565) (lf 1116987273641803820) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441748119) (lf 1008923971389489238) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 828739301008474124) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 7084387479601361141788) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1008911876090232886) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843421) (lf 1103478675124649996) (lf 1843421) (lf 1843421)) (node (lf 3227975) (lf 747687700647411732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 9060139048) (lf 7674638250666331865110) (lf 4630683653)) (node (lf 102816082665643) (lf 136347495350312) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 1035930177333149754) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 1071931485487005704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 105562176995392) (lf 972891874627551264) (lf 1695889)) (node (lf 105564995944592) (lf 810742498443296812) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 109959619412040) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155863) (lf 136348770959472) (lf 8191327243009885143088) (lf 5973155863)) (node (lf 104466155454618) (lf 8265006135112823734324) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002144061571222) (lf 117656200806486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 6789194529629104635916) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 900805695837372444) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 112157702848566) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321423) (lf 134701180551200) (lf 15101321423) (lf 15101321423)) (node (lf 3293521) (lf 936839987327189012) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 8191291199919214952470) (lf 1368199)) (node (lf 97318390292645) (lf 1008916274136809512) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 963875880890449984) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 693629111553441800) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731785) (lf 112157702848523) (lf 7231952429390097743908) (lf 2214731785)) (node (lf 1387139475112755220) (lf 7822284272944942678060) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134419) (lf 1026932873683042380) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 738667307118788620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437539397651) (lf 85769423487004) (lf 8191246182614638837816) (lf 32437539397651)) (node (lf 105565935485086) (lf 9150539922645040398388) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526426865737) (lf 1035953266137808996) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 765694402843820052) (lf 3522857) (lf 3522857))) (node (node (lf 55528894308389) (lf 8412724189696705167388) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 117656200593462) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890961617) (lf 1103490771497566246) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457381) (lf 882809985133166612) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 747680004065984534) (lf 286739)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095364) (lf 7379562422871689527354) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1603336999258325028) (lf 1103512764549021776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1071946878649925664) (lf 1400971)) (node (lf 4228243495) (lf 1117010363385823272) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 918844283602698312) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 7969732104954111623176) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1117010364661170262) (lf 7453313359374526644262) (lf 12013756563)) (node (lf 3825655849) (lf 963864885371519020) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 9150611997831264501844) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 10537353356) (lf 9150395794262824747036) (lf 7674737355146901635140) (lf 10537353356)) (node (lf 13624713411) (lf 918836583665713206) (lf 13624713411) (lf 13624713411)) (node (lf 1117015867454570696) (lf 134699301470216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3408183) (lf 91262015504404) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 837755301926486044) (lf 7969732112650693017622) (lf 1597587)) (node (lf 31338833174537) (lf 98963563118632) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270277) (lf 7896161328929044070458) (lf 14564270277) (lf 14564270277)) (node (lf 13208400238163494748198) (lf 738665108095533064) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7526974222789667537028) (lf 125353386082358) (lf 972878680487821344) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 136347495776296) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 1008916276150272072) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 7010591485112017682440) (lf 2007269) (lf 2007269))) (node (node (lf 963857191810515078) (lf 1117018061242564708) (lf 6789194546121779052586) (lf 963857191810515078)) (node (lf 16644571321) (lf 837768490630168628) (lf 16644571321) (lf 16644571321)) (node (lf 135804250415303) (lf 8486529212276024311894) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 909804095509102604) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 105560632983606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1103512759985618956) (lf 15101305045) (lf 15101305045)) (node (lf 3408201) (lf 855774093314916372) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221568645) (lf 109955994943499) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 837765199746654346) (lf 1116994970222805032) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 1116994970625966138) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711983305) (lf 6124994647185017716744) (lf 16711983305) (lf 16711983305))) (node (node (lf 1302663) (lf 963880280480464968) (lf 6789149506826970382372) (lf 1302663)) (node (lf 3959873587) (lf 864785690750533676) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 954875278705459276) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136356019618006) (lf 7969885227341442498568) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 3825377289) (lf 136347898544135) (lf 7674701319752812838968) (lf 3825377289)) (node (lf 1564735) (lf 864790092957876276) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 8781442889593360089100) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1026937269984591926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038159) (lf 1103473179177041956) (lf 14967038159) (lf 14967038159)) (node (lf 3424597) (lf 1071950177184858132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899020805) (lf 1008900883591462956) (lf 747682203089240090) (lf 4899020805)) (node (lf 97318390243469) (lf 109959619084328) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1008911877164236864) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 747672307484590088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 963886877818667092) (lf 8781478931584518651940) (lf 5436088337)) (node (lf 134152566751396) (lf 864785693971841068) (lf 134152566751396) (lf 134152566751396)) (node (lf 46734814781461) (lf 112158642667596) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040481) (lf 828739301008375820) (lf 1040481) (lf 1040481))) (node (node (lf 102815008792731) (lf 7895981168451274506268) (lf 8191291218610912624696) (lf 102815008792731)) (node (lf 35738356228129) (lf 963869283820683316) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510288969) (lf 1117018059967430756) (lf 6510288969) (lf 6510288969)) (node (lf 3391789) (lf 882787994900283412) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499043) (lf 1008892086894460956) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 123152819290166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709958062288) (lf 1103478677137915946) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408231) (lf 1071961172301299732) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 882787994900365334) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1035922479140667432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 8265006138411358617658) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789605) (lf 5682227753418909384712) (lf 15369789605) (lf 15369789605))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 936839987327189024) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 123152416636968) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 954873079682203720) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 6789149491433807593480) (lf 679987) (lf 679987))) (node (node (lf 5704491029) (lf 123152416636939) (lf 8781478932684030279718) (lf 5704491029)) (node (lf 4362543157) (lf 1008900881645305900) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 1035944470984310868) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7231817308207136849932) (lf 3178765) (lf 3178765))) (node (node (lf 14765236364) (lf 954848888547098652) (lf 8191327254005001420868) (lf 14765236364)) (node (lf 14161600707) (lf 1026922976333217846) (lf 14161600707) (lf 14161600707)) (node (lf 14967005387) (lf 1103483072902791176) (lf 14967005387) (lf 14967005387)) (node (lf 3440955) (lf 104457765650452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 7674593214670058078230) (lf 872488965)) (node (lf 31339370061833) (lf 105557411676200) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013001) (lf 963872583295090746) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 828737101985120264) (lf 16577847527) (lf 16577847527))) (node (node (lf 647185) (lf 900822189384204346) (lf 936853181466918944) (lf 647185)) (node (lf 91882494649641645491191824) (lf 136347898544168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298487312) (lf 1026930674659786824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 7969822176946659196936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 126451354222603) (lf 7010591507102250238000) (lf 1543675913)) (node (lf 34638576050203) (lf 1026919677798301748) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 1026938371241181270) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522841) (lf 7010501415318493364236) (lf 3522841) (lf 3522841))) (node (node (lf 4362346525) (lf 8486367050803601473564) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 1035937872303685686) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832803997) (lf 134702522892308) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 972867685371379732) (lf 3260747) (lf 3260747)))) (node (node (node (lf 882795696314450053) (lf 116557561364520) (lf 8781478923887937257494) (lf 882795696314450053)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 900825487046672448) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16644866248) (lf 7010438362724686807048) (lf 16644866248) (lf 16644866248))) (node (node (lf 1695903) (lf 109958276907019) (lf 6789167521225479897124) (lf 1695903)) (node (lf 12550824099) (lf 1026915279751790636) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 963882477557563468) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 7969930263337716285448) (lf 16712130745) (lf 16712130745))) (node (node (lf 5972959241) (lf 774704900767809564) (lf 7305793459875714990136) (lf 5972959241)) (node (lf 34638576148527) (lf 900818889976905780) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973401685) (lf 1035951068054077536) (lf 5973401685) (lf 5973401685)) (node (lf 3162407) (lf 7453313345080875483148) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117009263874179126) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1103490771363348516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359063) (lf 972874282441244692) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 1116987274916986924) (lf 882790193923620890) (lf 79174032212100)) (node (lf 792728653582860428) (lf 112157702848552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1026926276613275712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 882780298318970888) (lf 16040902862) (lf 16040902862))) (node (node (lf 14026940557) (lf 116555346771979) (lf 7674737337554715590692) (lf 14026940557)) (node (lf 65424633159703) (lf 900814490990870572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 8486466160781729382484) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991297) (lf 909804095509004300) (lf 991297) (lf 991297))) (node (node (lf 12550643867) (lf 774704905331245084) (lf 8781650079365475319864) (lf 12550643867)) (node (lf 106115624272048) (lf 1008905281033994292) (lf 106115624272048) (lf 106115624272048)) (node (lf 119311441764553) (lf 1117019159479009382) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522861) (lf 999881586956746772) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 125351842578486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181475939) (lf 1103496269726875696) (lf 7181475939) (lf 7181475939)) (node (lf 3391851) (lf 972885277557686292) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 999881586956828694) (lf 1597573)) (node (lf 126455045701766) (lf 98959670804520) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027399367) (lf 864793390553235514) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 116557292929078) (lf 882802288551657504) (lf 86321394720901)) (node (lf 12819226795) (lf 125351439925288) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 963880278534307912) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 7969741112153366380552) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 7969876236634862157862) (lf 1237015)) (node (lf 4362543145) (lf 9150611975841031946284) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 116556689178708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 7969687071156861091852) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1035913683047727132) (lf 8191327255104513048646) (lf 4228128799)) (node (lf 1613893) (lf 900825483422728246) (lf 1613893) (lf 1613893)) (node (lf 122060556353690) (lf 1103496267042521096) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195205) (lf 114354578259988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 8781415873493153955862) (lf 1409392645)) (node (lf 1400875) (lf 123151745204264) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 909801896485748744) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 900825487650652224) (lf 972885277557686304) (lf 1187979)) (node (lf 864788446912544912) (lf 7379508371979579588652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 109958679838792) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 7305766411889671651336) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475607) (lf 136348770959466) (lf 8781478938181588418608) (lf 3825475607)) (node (lf 105015911276715) (lf 7084387492795500675124) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068439) (lf 117655261233238) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293467) (lf 7969741114352389636108) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919820304) (lf 7822320292945868685340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 954875276826345526) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913153249393488019486) (lf 134704670638100) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490125) (lf 828753594659684372) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 125353386082344) (lf 7969876227838769135638) (lf 319495)) (node (lf 1351106279510458404) (lf 1116998268757737512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 918839885556187200) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 7674521149379438624776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 963882479503720524) (lf 6789194542823244169252) (lf 1140957193)) (node (lf 1387139475112869924) (lf 7084387488397454164012) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 8486511192379956658252) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 8781623031379431981064) (lf 2007261) (lf 2007261))) (node (node (lf 10330573028832359645192) (lf 954848888546983964) (lf 8781532985775163473976) (lf 10330573028832359645192)) (node (lf 864796144299262110) (lf 8412670159695316156468) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901719) (lf 1117015860944175200) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 693636807732150292) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 8486466129995403804700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1035945568885194806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 1103475378334548006) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 936849882931986452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960827576454) (lf 837768496066019380) (lf 6789149501329412243482) (lf 109960827576454)) (node (lf 1062946280693858444) (lf 1026937269984591912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 105560633327680) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 972852292208558088) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 936845489248239752) (lf 1117009265149542484) (lf 8781623046772594769956) (lf 936845489248239752)) (node (lf 1515577) (lf 7896161321232462676012) (lf 1515577) (lf 1515577)) (node (lf 121510599237829) (lf 963886876946251860) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 1071933684510261260) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 7084360458003596869660) (lf 8781532989073698357310) (lf 1286173)) (node (lf 12953518256) (lf 1035926877858742324) (lf 12953518256) (lf 12953518256)) (node (lf 136903762043081) (lf 1117019159881777254) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309873) (lf 765696601867108372) (lf 3309873) (lf 3309873))) (node (node (lf 1026919682631049378) (lf 85769424027676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 126451354222646) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 1103496270263746616) (lf 15369789603) (lf 15369789603)) (node (lf 3539307) (lf 972891874627551252) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 6789095455934860443670) (lf 155659)) (node (lf 56627600613411) (lf 837764092583575592) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120437257) (lf 136347495825462) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542276) (lf 1103496271203270726) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 614411) (lf 963869285364187188) (lf 882795691481792544) (lf 614411)) (node (lf 7449485359) (lf 116556688949288) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 918844282260521032) (lf 6375989323) (lf 6375989323)) (node (lf 7583965233) (lf 6789140484234552836104) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 117656804786262) (lf 7010591501604692099110) (lf 10403111059)) (node (lf 35737953558569) (lf 8265105209906579554348) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269854716100) (lf 1008922873220038740) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3482023) (lf 6789077436038792790028) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 8486313007608072929308) (lf 8191291221909447508030) (lf 10477894764999764770828)) (node (lf 5570617411) (lf 98964503134260) (lf 5570617411) (lf 5570617411)) (node (lf 1008925627905638600) (lf 1103458883646619656) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3506485) (lf 936833390257324052) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 810733704162213916) (lf 6789140491931134230550) (lf 1335435)) (node (lf 22542605918217) (lf 963869282075574312) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 918836586081779770) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808136231) (lf 675614712372822024) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 123154362794038) (lf 882806686598234144) (lf 112710479093893)) (node (lf 1450033) (lf 126451354222632) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1008916274808094792) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 8781415865796572561416) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 125351842578443) (lf 7969930279830390702118) (lf 84023517546408279781031942)) (node (lf 12886417588) (lf 1116987273641852972) (lf 12886417588) (lf 12886417588)) (node (lf 122610110881991) (lf 1008923971792142422) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 855760899175350284) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1026926274868150326) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810645) (lf 1103483073171226636) (lf 1810645) (lf 1810645)) (node (lf 3260743) (lf 765702099425329172) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 102263909990440) (lf 7969786155846221561878) (lf 4630814725)) (node (lf 102815948431523) (lf 8456159272) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 1116994970223198266) (lf 13893198019) (lf 13893198019)) (node (lf 16711999717) (lf 5682272789415183171592) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302667) (lf 105561572507659) (lf 999917870841004064) (lf 1302667)) (node (lf 1466419) (lf 9150395803058917769260) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1117002667207360584) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 7674728314962298044424) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214764553) (lf 9060728944) (lf 8781623053369664536624) (lf 2214764553)) (node (lf 104466155389082) (lf 8412580087702768582708) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076770979996205891734) (lf 1117010363788755030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 7010555458514021908492) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 8486421093999130017820) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 1117004865827602486) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321375) (lf 134701314785312) (lf 15101321375) (lf 15101321375)) (node (lf 3342673) (lf 972868784883023892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 8456044555) (lf 8191327228716233981974) (lf 1630343)) (node (lf 97318390292621) (lf 1026930672914726952) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 963875881829974080) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6789095448238279049224) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1117004867103031372) (lf 7305739405685070168100) (lf 3288473609)) (node (lf 101716973740197) (lf 7896071249239915102252) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728707) (lf 1035940071998275660) (lf 1728707) (lf 1728707)) (node (lf 14093884494345342271550) (lf 747674506507747340) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10404098780955983101962) (lf 85770363011100) (lf 8781541992974418231352) (lf 10404098780955983101962)) (node (lf 105015844126878) (lf 954862085505450036) (lf 105015844126878) (lf 105015844126878)) (node (lf 5973385289) (lf 1035953267077333092) (lf 5973385289) (lf 5973385289)) (node (lf 3260715) (lf 792716001010696212) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1026943867054456886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 1103492970520854566) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506533) (lf 891817184522125332) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 792716001010778134) (lf 548883)) (node (lf 56628540137507) (lf 963864884028997672) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095304) (lf 7527136375461634375738) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 195719848296484) (lf 1103512765085892696) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1663115) (lf 98965107114036) (lf 792724797103849504) (lf 1663115)) (node (lf 7449468967) (lf 117656200593448) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 7896161336625625464904) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 117656804900950) (lf 7674674288259443916838) (lf 14161240211)) (node (lf 66524279136297) (lf 963864885774172204) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232775721031) (lf 1026937271729553492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 14765236378) (lf 810733703289798684) (lf 7969885260326791331908) (lf 14765236378)) (node (lf 14161584323) (lf 954865381221548086) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454554312) (lf 1103472077786349576) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424567) (lf 93461307195412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 864776899690758172) (lf 6789149499130388987926) (lf 1597603)) (node (lf 31339370061861) (lf 1116991671687872552) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 9150539925943575281722) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911075) (lf 747672307484491784) (lf 16040911075) (lf 16040911075))) (node (node (lf 7527046280383705464964) (lf 9060614198) (lf 999900278654697504) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 8456585256) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 1026930673317609544) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007253) (lf 7231952413996934955016) (lf 2007253) (lf 2007253))) (node (node (lf 117657878806662) (lf 125352782102539) (lf 7010555475006696325162) (lf 117657878806662)) (node (lf 136352328261812) (lf 900818886352879668) (lf 136352328261812) (lf 136352328261812)) (node (lf 119311441649815) (lf 1026938369899003990) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 936825693675978764) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 837755301054070812) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 1116998268757737526) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305037) (lf 134701180551188) (lf 15101305037) (lf 15101305037)) (node (lf 3457353) (lf 882795691481792532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 112159246352424) (lf 7674674279463350894614) (lf 11074117765)) (node (lf 837764100167843978) (lf 900825483422728232) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 7822320312737077985344) (lf 44535388921869) (lf 44535388921869)) (node (lf 16644882660) (lf 6272568599774962565128) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433735) (lf 1008916274136809479) (lf 7010510435711887654948) (lf 1433735)) (node (lf 12550840499) (lf 954857684640120876) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 9150539935839179931724) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 5972860937) (lf 136348502573176) (lf 7969849224932702535736) (lf 5972860937)) (node (lf 35738356244535) (lf 7822320306140008218676) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348821) (lf 1026943868799320160) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 7010591487311040937996) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 8486457122796149047324) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1035944469373550646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 1103478676735262756) (lf 14967038111) (lf 14967038111)) (node (lf 3473749) (lf 828759092217905172) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2751602697) (lf 1026915279751708683) (lf 765696601867157530) (lf 2751602697)) (node (lf 130304007577765) (lf 954875276826345512) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1008911878103760960) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 792708304429383688) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 1008922873824018516) (lf 7969849213937586257956) (lf 5436219409)) (node (lf 134152768102564) (lf 9150449846254446313516) (lf 134152768102564) (lf 134152768102564)) (node (lf 48933972254741) (lf 1117004866230616140) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040449) (lf 855760899175251980) (lf 1040449) (lf 1040449))) (node (node (lf 10671595675) (lf 8264916049926136627228) (lf 8781587028970692018232) (lf 10671595675)) (node (lf 35738356162593) (lf 963869284760207412) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120967257) (lf 125352782200932) (lf 8120967257) (lf 8120967257)) (node (lf 3440941) (lf 891795194289242132) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1117015860944044086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709823844560) (lf 1103483075587145776) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424615) (lf 891820483057057812) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 891795194289324054) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 94565516541992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 8412580091001303466042) (lf 13490512069) (lf 13490512069)) (node (lf 130307497681061) (lf 630578716770140168) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 81000833945388945089052676) (lf 102263909990454) (lf 972868784883023904) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 123152819290152) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 9150539933640156676168) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 7231871349203642138632) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704687637) (lf 123154362925152) (lf 7969849215037097885734) (lf 5704687637)) (node (lf 3825639465) (lf 1008900882047959084) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 116555749605460) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 963856087936057372) (lf 8781560015069509140550) (lf 1302559)) (node (lf 15235342531) (lf 1035930175722176566) (lf 15235342531) (lf 15235342531)) (node (lf 14967005339) (lf 1103489669972656136) (lf 14967005339) (lf 14967005339)) (node (lf 3473723) (lf 107756703186964) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 963856087935844363) (lf 7969741119849947774998) (lf 1409359877)) (node (lf 10920724719606218145828) (lf 109955995058216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 1008908578629353530) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 855758700151996424) (lf 16040911047) (lf 16040911047))) (node (node (lf 385035) (lf 963872584167505978) (lf 972881979022753824) (lf 385035)) (node (lf 91882494649641645491159056) (lf 810742494550982700) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553901350691461298454544) (lf 1035937872572366920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 8191183105831576469512) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825393685) (lf 126452293746699) (lf 7231952435987167510576) (lf 3825393685)) (node (lf 1414164371814629418) (lf 1035926877187260468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 118211661586583) (lf 1035945569153761366) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 6509830173) (lf 864776897878818844) (lf 6509830173) (lf 6509830173)) (node (lf 117111747322053) (lf 109958679560246) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 134703328296980) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 999889283538255892) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 117656804573224) (lf 7969849206241004863510) (lf 1105927)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 8412634137495366893632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076604459) (lf 7231799291609604079624) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 109960223391816) (lf 7010528450110397169700) (lf 1695919)) (node (lf 12550824083) (lf 94565516623916) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 963882477960216652) (lf 5704933443) (lf 5704933443)) (node (lf 16711884985) (lf 8191291192222633558024) (lf 16711884985) (lf 16711884985))) (node (node (lf 5973155873) (lf 810733698323644444) (lf 7453367412465659838520) (lf 5973155873)) (node (lf 69823216705591) (lf 7896125296833490157620) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287348809) (lf 123152819372128) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 7969822179145682452492) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 954848891365916700) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 116556688949302) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018337) (lf 1103496268921569316) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 855785088431357972) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 94566456066059) (lf 891797393312579610) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 112158642372648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1035933474525855808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 891787497707929608) (lf 16040902830) (lf 16040902830))) (node (node (lf 11879456905) (lf 116557293158484) (lf 7969885242734605287460) (lf 11879456905)) (node (lf 93696104730989123407855654) (lf 9150485875051465343020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522401300) (lf 963886875604074580) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 925793) (lf 936825693675880460) (lf 925793) (lf 925793))) (node (node (lf 102815008776339) (lf 9150359765465805717532) (lf 7305793463174249873470) (lf 102815008776339)) (node (lf 12953567416) (lf 1026919678603984948) (lf 12953567416) (lf 12953567416)) (node (lf 136903762043093) (lf 126452293779558) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178801) (lf 84664543035412) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 1026906485403975708) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1117018059967332406) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 1103500667773452336) (lf 7181492323) (lf 7181492323)) (node (lf 3441003) (lf 936857579513495572) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1071939182068498454) (lf 1204359)) (node (lf 126455515504774) (lf 864790088797028392) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497435301) (lf 6493884492663606050824) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 116557561364534) (lf 891809487940616224) (lf 95118293082253)) (node (lf 16040452267) (lf 125351842578472) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 963880278936961096) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 8191102041038283653128) (lf 2023635) (lf 2023635))) (node (node (lf 3691175955) (lf 1117015862219309152) (lf 8781532975879558823974) (lf 3691175955)) (node (lf 66524816023593) (lf 1026915281496997932) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511405016791359471638) (lf 1117009264277127252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 738667307118886924) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 85769423601692) (lf 8781623070961850581072) (lf 6375612447)) (node (lf 55531042021443) (lf 918839882200645686) (lf 55531042021443) (lf 55531042021443)) (node (lf 122060556288154) (lf 1103512759717183496) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227973) (lf 118753161642004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 85770362912779) (lf 6789194535126662774806) (lf 2483134469)) (node (lf 58827831877675) (lf 125351036895272) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175202411205714526218) (lf 1026922978078392378) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526599) (lf 936823494652624904) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 1035933476472012864) (lf 999906875724562464) (lf 1187975)) (node (lf 105564995961004) (lf 7822230229749414133804) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 1117002666804592712) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 7674701293364533772296) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959255) (lf 8456585227) (lf 7969849220534656024624) (lf 5972959255)) (node (lf 105015911276699) (lf 7896044232040197341236) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 1117010363385987158) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326235) (lf 6789167508031340363788) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 7896107269240841109532) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1008918473160097846) (lf 125907571875973) (lf 125907571875973)) (node (lf 12913288357932668928030) (lf 134706147213332) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178833) (lf 855775192826560532) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 125351036780555) (lf 7674737329858134196246) (lf 581639)) (node (lf 1351106279510458380) (lf 105561572507688) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 7969669054559328321544) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1026932871938015243) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 1387139475112869908) (lf 8412553061706957799468) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 1026932872340865100) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 675616911396077580) (lf 1941725) (lf 1941725))) (node (node (lf 10330573028833030733832) (lf 1008892084880736284) (lf 7453376419664914595896) (lf 10330573028833030733832)) (node (lf 105565935583406) (lf 8486457135990288580660) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332287332425) (lf 123153758945376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 82465519747092) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 963856089681149980) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 117654858416182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 1103478676869480486) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375461) (lf 972878680487821332) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109960827576452) (lf 900818890580885556) (lf 747687700647411744) (lf 109960827576452)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 105561572851776) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 999873890375434248) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 116557293273172) (lf 6789167522324991524902) (lf 1204243)) (node (lf 35737953558581) (lf 8412670155297269645356) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 8412724220483030745172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 6051207673089068548108) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 7379508363183486566428) (lf 7674737351848366751806) (lf 18143888236565)) (node (lf 1597507) (lf 1035926878798266420) (lf 1597507) (lf 1597507)) (node (lf 123709622493385) (lf 136347495825514) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375413) (lf 828746997589819412) (lf 3375413) (lf 3375413))) (node (node (lf 1026915284114751620) (lf 1116978477548830748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 126452293746742) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007363) (lf 1103500668310323256) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 999913472794427412) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p30472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20643ce474d90321d3234bc80b0d2d1c06403869680271c0400946ff8dfe004a10cc06504314a7e2da91eea3b702348ed40b3811202ca057c089015d0bb635882ec8893023c224421d80ca087210dc06504350946046825084930234124424b811a092a127c08d049d1406357850087df019c1f7412b80c604aa098c063026101f6030807c815b022405640ab811202aa058c089016104be031812e825b018c09646218d5a1882283c6af0a0d140e357850289ff1abc27f45058d5e141203cc06100f10bae35882ea85df1ac417742e98d620ba236cc6ab0db105ee045817a87e3019c1f843f380ce0fca1f6c06707d9472635891c8a38b0e4c8e251b3809646ca8ddc0f9237508860328220a46f0a9491b529d8f0a1dc640287709f37198c13b4f2d9e5a06040bf8ef49e5b3cb40c18f9aa537007c01683ee8e77020c39d43f580ce0fd239dc1690e76090a94cc5d1249713842d0473ba4961cea3dbc7990f6d4a5e01683d0a5170194945467f853e19fa94ac061009601e2392cb9906a2302205dc725017501d6024806100e9474602591d0a52703ec24a80d8a5231d5404c49a5884a01e24c8c99106a6269203fc04d00fd4a3e14c82c28e571ffc395528d8d0a12ca945c63904354a263d0870aa50f0164043870324d54a161c28442a50703ec93e528187ee133a93fc7a30f6720643d9527d811a0a4c06c471f80b202ec38f88170e1601cc001824ca4f72a9c555866f156549e6032829501b149de20384b0a4eb031406b82c0a4e70a5c1b3421f80ca087a938c035013149be06282c2a4d711f402c838524d549b602c926b88020f72391c723017549a63df84b28e471c8c38780728e531ca405d52678182034c16044438cae110a8d7c5db235d499638f80ba849b09341094a3386a228ca931c0d501a619ea930c6230cfd497e1b782b6a4bb176c25b525b8182034c1615259852e48d290ac0130176485437f47698fb21da292bc0d7099d495603181b10a5604b23cfc80d0f3d1eae3cc87aaa4a70dcc16149c58dd227123aac75501754946027826b039a07ea390c721017546be05d84b7235e1c7a927c6e91add4936387871884830cd4120479390361e4a925c7ff0ecd492631c9247854619da912c7c70f321c7263fc6eb18fd2d8604480f304da489237ec6fd0f8d27468e88378931327445b0811513112746089811713a1086614a8218a48b1e143b1c8050ec5490e2bd832a97031bac5c0523da47a360a393c72701751f2e40d87caa4830b2c16f4c1b85960ce25d5cc1b17560d3c1ab8c7e975730141a88baaa47f1be46c0523d8de2360291dc2cb05b948e61668357067148de24b80d8a46b06ac1b3470581e21c124bcc2a50cf525de4bc86e912ed48160319204a467012c8e7523181aa48be06b8366a45b018407c843700f91d6640687588e1f2034387472d80b602ec39681268f2320743c8471790321c5a915c609241f1a5c90787dea44b013c055475d80ba48923aac71f102e1c52382c089009202aa381c7ab0dfb02ec3828728800b1d543ae86fd0e061c2c3d48004a4531c8c05d4005800a01ca913c0bb07ba1c8c3d2c80d0f4948960e28212a377012c8dd5223a44602ea3bcc09505621c5c40c87788e5b1cb44068722a4471c9c15a877d8e061df2002c00507b94886150921f80ca086290ec7ff0e75486e0f28d20a42348443aa5219902e1d5239bc8190e6d1e8640b87a0a42f02ec39b921590321c82909c367052e0df203ac0f100e91cbe39787ff0eb5484640b870aa41f20744034203811a080a906c7030eb91fd640d87f4a4170a5c07982c0849b1d7405d87030e4d080e14e824c83fb07f400d8202a41310bc03d520794321ba450d5205835e04aa03dc06100f5480e50b86eb1435200e03282a10396086a383c7071005480600e802f03f547fe8fd91fe80ef013403b51ff965647f63758b26a3f71ba43788b2886c3127c2f3435f86c2034c1af51f98d5e0edc2d984fea3db47b43c851f783aa075c354478190361e028fac0d70ba147ce1578b1aa3e3013c0ff51ef8d5613642bb85008f1720743c551ed903a1dfa80fc12505f1202640486968f9b204c3e647338296407a384c7090e6547ae038855b1cbd47a62d88190a3cf1f243eac81d0fa9479608982dea3c70b7c8f0c7430f07204c3c151df8dd62c7a301c02b005a180a8eec6c50ab2049428e51db853a0922268c5b30cbe0f0423844c7898e031426851d98aa2475e26a84f0a3ab006401683ca839f073c0e68348a3a70d141a4808d039a0a7412541118a7614cc08851d180c203dc03a51cf80c210e403d51cd87de472e318863b0d51472616782e8a38f032c068803083a3073c0e886a88a871b2c2a1806709320fba8e2c06709320fb28e1c6d70b1d2c8e8e186630c1a17d459151c38cc62c6a8e0c4a301b111de2d78476a37f018403a51bd8b5e11e28ddc061086e01e28dcc6630dc146de24a84cea36b195432886c70db146ce03080f700f146c6030843100f146be40b87bea35b0a6433e45498a921a7c2a1442b8bc21b82209c49300ce104c1c583ee883f0184249841f07dd01de03080f9085601da8d5c1f903e200c28d4c5b70dc1469e40887e190361f828d2c5af0dc1468e25e84c501b10c7e26e84df006108860e9829b04410c2e185831f148546861068307046d) (ReplayFast.packedGroup 6 0x41ba804c4f31e1f0b7c734c7890fa524f626d85a086730ce443a883c925b0224045819290eb0224045818c86730ce449e823f1e1d0ce645882cd10ea0ce41ab8952867302f40448017011a022c19c87950fba39a413c82750cc2077c49693b3127939a61b99009237e41cc09d8e68a5db031c976462f8c5e1aa2975d32104f51e5e3f98796a0df4bac48f4f7d83c64dd2787c089011a022c787906f030a3df29d9c5f50c113c9e044808b1e273c4c9d98f9503063c9a789cf1320e54ef68d9837ca7771ac437053b98fa213ca925c08f0116492a9dbd25f05f14ed636f81909f031b2436c4f1b830a05fc78d4f139f02061478953b382fe06047774f3183063cc2537c2952765076e53e8a6f0746298a0ecc1d903b61aa29d9c1cb043513362e880c109994bce1c592f2a763189c1ef53af88924eb62d49368a757021c24387b0a32b175c2ee8ed683d3089c0e081e8a17f46542ea85dd217d46568ca85db21794ea60d5834102f54e9e2d7845f0dc14e962ce84fd0bca163a9d1d15b080e45aa9d0c4a107e54e7e14982c0a73b0734124539b8de21ba466253998dea4e6437586ef19014e666c286f919091bd637886e90dea320a9c7c063271d4d0e2709342a72f15cc9a453958bea1832968c05325a14e4e227844d1de14e4677c81431dbd4e3e0338548a64711fc200932307bd4176205840720b91c6e90e871b012d4e369268094a717014c018538981ae031410d801b00f10ade34282b6a70f06a49c2c10702594e0e2939381893e0fca9b0c49926c14dfe1a091daa6fb09c4162c0f3015d0afe16280c3057d4dee2db80a903294dde9bb837ca6f3128c8d65377a5b217ba9bac5f30c114dce26a854f09e54dc6315936f8fb61f7a915c5f324554db62d686e0a6d716b427f536989c216729b3c4db23f14d9614e8364a6c716049ad536187260fba1e9c6930c190f261e4801d07a54d7e07a80aea6bb1e2416e49378d4a188249ac9370dd624d29adc5a709b614029acc2cf06914d5e3e587e10c0e1a44278535589b614129a9c1f505d94d4616782eca69f0f04282534d87764d2e26c8502a69313642805347878218828f6d1ed24814d16335865aa68705d42ce4363853a0d8a9a0c79d0f8117ee2fe85fb00614cfe26d859aa67b12942f5533b8ee21e5a99cc11903114cde3ba8260a66b07341255333810e02142fa865ca6630a741a09234a65f01743d487a5241a48a40048212a65b00640fd532b8b52168220ac38b082a0fb2994c05101594c9e38b87a29e9303a406e80e71e914c961ee9323a51201ca990c6b10d5a080298fc0e108a2010404c531d8b62065298dc5cd09c2166a98cc1a9020e05ea98bc0c5018619ea98ac10d059e05ea989c0f7236301348d85311835204aa987c4e10b4a170c2cd530d871614ec967530b81c601042298098821f05ec087859aa6130b0406b84caa5f703dc97d4435886a01f2983c0c10581190601c80728c7f18fc32086a8a60b16cc35786e0a60716d43705301872e0e5435452ff871e0f2a97ec49307dd4bee21b807ca5f3106c1f952af81e64aba97bc0fb05854bd624f83f4a5e7105c1f752f189021ec2977c29705814bb6012812aa5d71bdc4a252e980c606bc06c52e781e60b0a957cb6104da013c95752e5836204aa971d205003246fa970c1af052e0dcc1ae52df85320b0296ec0fb09954b6e1ad80d8a5b30a5c0d99292a38306cc8e052d78aea13648fc52d58bba12c2969c38107b548de0d78063246d4b461c783cea3830a948e052cf893e0fb2966c6150d514b2e2298096a59316cc28052c781f246fa962c6d706594b0e0178200a583124c1f652bf85ce080295ec61d25771b5c32a52b98c46194a95bc02f07994ad60e881fea5671aac37052698f6249a20e7c1cf03f54ac6152867ca55f02bc956c5b7031d4aae2958130a5531c3c03952a787160fba952c38107b94a8e1c58417079d4a863df84b0a5230a941b252878c3a0f3a194c36906514a1620b8812a4ef03d423380aea4e30acc1c8c6f905610e3e1c8838f0d5109ce027827308de02ba936c1a30f61499623786e0a4bf1e2c3bf525d84e61b823bcc28304461de28e6c5b503211de6070803f04b61de24d2c42525292076297842107e5206e02591be90331b5c329477981021de240bc0812521093602e824c9027019c8e6480d890a4a1a002c05f0009150e2a1854484830214120480b81d249da404c48124b9201e142925e8887021c2214805810e4a12400c06713491ffe23f926c8ff30204938407380b201ca108c05d04210266040809882cf020c0b34169810605a21eec05f07b9025604080948883021c22043db80be0f6a1f0c05f07c10f7e02f83de842b017410a421780ba085a109c05d0425049e02d8126887f021c21f40978102025a04dc0810135090e04282428fdf204c40447e390261fba3c7c8130f1d1f7640987e28edb206c3b6474190361d02009c80d00251d3e406874e8f63205c932479b902e1ec23c4c79b0f111dd63cd87748ecb1e6c3b247478f361d1a39ac79b0e691f463ee87d08f7b1f743de47458fba1d123f9c8050ff11fc640287f08f7720143dd47af900a1eba3f2c8050fc91c0640e87008fd720743f947db903a1faa3ccc7990fb51f1e3cc87c68fb31f6440047538fb21d4a3ebc7ff0fad1bfe40c86fe8f3b)) (q (ReplayFast.packedGroup 6 0x210c25585f3109e181c1db87e710a61f44424c11709ed033649988a1019e033405f8063117a21149ff884920360b0c43182f321461a1485b9291219122f644c8933019e02fc03182c327fe08ac823813b214522667678933019e02fc03280611db63a749f88ed711a639f445e864b05863aac44c88bf1091234e03180611cbe0c9446993dd10864fdc42981171c81234e192806500c23a740318e5f002a008446982011d1a088c75583731d820bcc43c81e511593b3e49988a11d9e019c0308edb080246729f6c06700c61004830d0610276430a80ec06500c6050c9fe493392661b540a24933a7ea4fec80e864b27da501c42b48af827e39aa453c64711a6229c25688af041a24caa03c6c927ed50160f2894a91a7191c32688d2917f24cc15788bea807088c1138eaa9297252c9ba53f591a24fdc9fa540180c601848168e8d027642229ffc06500c6018474e90370276425a9fdc06500c601849fd8e4d27fb053c7b153fb80ca01840a181391c5d4fe616481e50be64dd4361920e91a32344480856d119923462ac855b11a14fde033806309b2151a80ed01d0c964fd69fa85670ac623429fac8ef0ada232280ed01d114e158c479c8f3041a2272453c8a7041a244a80ec8590ac6214a76bc0d1019a1b242e848a191423b5c767c0d1019a174403180670d92240e270854691433b5c767806320ce2284481813b218d3b3e76b88a11d9e240c031815520394fb62ac88a71226083442c4ecf9dae22840a1890380ce018c0308edb1cc2144c76748a180c63b5c033854927d9215e48188a1041a215a9f8c0d1019a4fc20a2c0d1019a018c0a293f527ee050c9f89052a7ef4fd406880cd27e245c29fac14501a20334031814102b2419c9f8cf810ba1051606880cd00c601847c085d11db63adc0a28e60a2db39240a28e709daf3b5c8b6472f829a1cbc9f893f39c6a04f471353f180c601840a493ef8266394a397c063029a01847248e2b026e39c20a6c14d02a604ec0a38f68829b05347c981411ebd053609a814d2021049e10b872f024d4f5e72e81331c7d45b636b80d1017e133c9eb5065826a04ec7d04ed781a203342be85d11dad226644c820d109321640dd88489daf018c03086d7086645b483281411dad4fb648786ed12014fae2d593e982ea063a44cc8a7037622629f3c78105bd22f646881bb11794f9609d81471ee10af613282bca7c716ac37053e1822e49043c387d111cd4f7e33181fea7bb215c0928844a7b708ac11390dc91a7226c10688d2a7b307d417753d780c601849eb904f1d6604ec85553d780c601849eb8e5d027a39ea9ebc153028240629eac22b2271479e06880bf099d477626a93d523ce47729eac11726e54f4e21c807ca7a346fc9e7c01b243d4f36141824c800b001410953cb821a063a9e4c1a9278f14bc09653c58b5606529e1c38107f60f6a9e0c1c1277f0a3c10952a989624aa43e1529780924a5a904c04d24114ee68e383eea72f12841f7535d8206060c0b3531ba3ee487a976c5a9088a4c6a94bc0f100f14a1618e8315145d492e2bc85e7271e468a1cdc49d073611224e6d24b0226045c4e6524b930a04545ae51e99f623ed42898f60a3cb0e94804c5f50c0d1a36346868f2011437e2d885eaa0e7079417087850f0e1f943e886090d2213ca80fc6df031d3dfe3de87e69ecb0b4c1764f5d8cc602a413c4f47875e0efc0184f3580324a5a796c05101653c9e2fa860912974d743f4493d8112023433081f504f524b608a88e692470ce406480c7017a0d9c1608374922315f47c048fd8af63e02478c4bf0bdd22e63e884f08d2f1f4434b48239f263dfc0c08eec8673208c45c833891db4ee43c348b98de21ba44a548b78afe13fa45ac60911631f943c248ab85924792452c2c905bd227e044808b23d1225e2d6939691173e2c0c08ee4910b15a4368487d84b209547a3487b9e6a095c86f485585820de2423c36706f1208e43a8822906b15dc35588349047209c411483589b21b249a592850a8d209e047808b0b4e24f2411c32505fa209c4118897105621ec44f82cb05be1e1c3e888e7114a023c98788b11155209e413811502262212413c827022e20d2411c8230192009c90f92ed106a215405e8017237e0224045891110fa049409f813b036e23b4720857b11e1208e00b83250192009c90f80bd237e0bf497680c7011a022c423882d104e208c16682df0efe1e1c3c587d110fa222c7178e2705e60d9c71b488b859a04ec0aa88fd05f21a34279487d9f1a38ac7af82f304563e541b98f90908f0c9417e92ed111621f442382c905be1e1c38487d1116a023c044808b1222049498788b6916b22e42b181b726e6057c7cf88b700e215f445a491f836e3e7a488cf5d1dbe06047af490d883a0fba47ecf65066a3d7245dc6c5203d222e00b8325019202f48df82fd25da031c047808b1176492c2cf85a10b72134c1b382cd20de222c48882df06ae1e1c7b58e370fa2050c27948bb8b4a22c445d48e789aa155427948bb8192031c1b3892306ae3c9a458c563036e1b5c7cf4339a5da023c04488bb067224b441e88b10b4a169c2d4891f11fa239c08a8563036e3cb47cf8ee3089e163c2198f9c916324b441e88b1011e022c925859f0b4224342dc84d309b623f4837c6c5024a155408a851d23ce13ca496c92d0b62) (ReplayFast.packedGroup 6 0x1b400781c701a202fc031811f041e10042658f710a2e0bd2107c11f00da01840e3800f00c6389c28b88dd07ee034405f80610996241c2548e3e823f234439786d70656003c2dc806700c623441fb8023002a01b41e584fb0a961a841e6861d05d901b600781c711a21cbc257811f041e145c2e9848b07ee018436b806d1c7e38f42338e111c56037c7f789411216177c44b90771c5901b6468872f0dae003c0e384af023e083c28b81a70b5e122c1fb890f00ca4f7410883d708ce11847e28fd31ff6021c1c2806c87af04ec771421187ee243c22585af041e1b5c9ee80dd006a069c1fb806500ae195430e821100e204ec7c683d71f15084609d8f90841f16bc1fb890f00c621947b8411f895e003c0e3848b0e5e0fdc48788d100c6203c8f38f71034e084477b846d24c901b6141822b01ce015c914806d0f4a047c1f0800d041e1cb2108c3f7121e479c36b844b11c63f4c10886e109fa470a471c0dd006a01947e28057002a0084115828307ae205c7d982530c3a07fa407c06123ce38fa257c00f038e122c39788d107ee018c03084011c4e145c95c83c1095e174c8e144af80c238f430e8e2d101e018c71381a70896015c25786fd01c6384423688e28dfb1bf425a44af895e177a71ec081010e38442308e3c8bbf01840328e2f0382203c0318e27034e015c91487290eb21e642e09325049a085c11182f31c66177c71b532581a2033c03086230cda19f472252b98e5e2344940c6d724a70fdc32a45df86e6177a860c7d30f120b927f7c6e90de2251a480c9011d6210248aa490188060fec75748d192020fdc011801511a216bc2d683cb24a6019c03090c11c7610247f750c188060fec71c48d1a182240400785b9271e0fdc06880bf0992118c468925380ce01847208ff907fa3fd28cac3f711a1430603390c1232a3fe42058ff6a32b100c2008ffca183019c03093fd1c75240600785b90bd20fdc8f385b9271e43048ca88d10b724e3c03180611cfa3b5472f85db0a2e24028cac0630802100c99250c187ee479c2dc938f00ce430446893ed233143062dc938f00ce018c0308e771d9a465472c8511120141960e2824ca0bf079c1728f759162183a3aec2890eb9208606880bf104136de8dc82c0925716bc1e543d78506070412d881701320f5c38c87590425244e11193cc915f392c4578e8c921f008c00a86af0d5a0f3a432c0d1017e1b84410c4650995177e06780bf0585116e06880bf08b6132a28cc06700c6417c09d90c08a2b132c32f8654870f1ab432f91a885e302fc940400f801e071e03380611c76018c7b7813b1f31003e007886507ee071c8f383f707fa36dc20184011fe63ff4011801500420bc47d990770c3a07fc27e91b907990bc60328fc5044e21620e3c00f0806100403181c720ca3dd20e3c063038e4f947ce41c780c6178c7b9813b1f3d003e0308e43038e003c2e180cc801f071c0308e4310ca003c2e185711235003e28480611b120fdc72085210a52003c44b85df0bc638fc43083b70dc1003e03083f712364fdc71f847f05e20e1c95c8821001e244a1c3c06101da38aa178c06300c2389c0cd8e2a801f018471a880f00ca38bc0318e271b12015c178800f1c8a0b1c31741c780c2390c1fb81c7019a23442c68e40838f01840328e2f00c6389c71a80571c5604fc72085e31c7e218423f83f901da1b5c17a83d90a2a14640e3880f070e021c0418e3d0b3238a2407c06100ca38bc06780bf051a0a0c71b92531c650e1e0cd8727241a0e1a0e3c0611c8238d436b80651c5e07040e481c71c5a1f7c407861d0c161b444954387824a085a0e3c1c9038e1c0217ac90f1215003e91487a507c2003c1c483870e5a0bd49ff42f18c4e0a3c91487a507c2003c1c483870e5a0bd417893ff8da21c0440753fd9c820ffc71f490f8dd2243a432c0610ba622fc4328e3f27ef0fdc8f353f58f0a1d8c11c53f18d461a742a353df8d6246a29eec2110dc14d3e32a86530bf21882108c0cf017e195433082c0823f0a0c02b8727241a047c1085325a0c604ec8624f2b8f020b92432c8bf07ee034405f806710ca133c7fb48a18b664d22432c8bf07ee008c00a802107fa100c6db91e71fe63ff499284fd10ca0f3479588a11f653cae0328fc5044e3caa432c0651f8a033430e8864a64b0fdc1fe91e71fe601947e280cd20ee21967d9822710c936de01180150d5e1ab41e78db6a523412c09d90a6a50f45841fe9158a0ef008c00a92869e570334432c6f310c93c5e78b907703063caa78bc18502fe3c5a471c6ad0dc2197c471519d8c321b8280bc06700c6405c09a8f989daf11b43704ecf89b216cc9a74e658cc602a423c48bf895a033445f4e15870a10fa499c1e5247523ce4698e2b1c22060471448d391a6385c0c18e6491a706140bf8e14917f1bcc4a048bd841a40ba001c01100064c92453c5f30c0d22869ef86e0913316a49dd40cd819a1b5c397486180ce2184431c401080e3fba430c06700c2217671d83f91c711cbe03180610e5d214e37b8946909f23cc429411f8242047c90a484ba64e025a1dbc023002a18641e741458cc21b82066c3b71266228406688a727fd03361db80cd113224cc00a8021028a0c9410093ff044e50021dbc0cd1d9e24cc45084a500ce018442c884b028a10ec326864b064a0e74431885d10c2))) (q (q (ReplayFast.packedGroup 6 0x24ec32588d48edf021404081e704c2243c3b748f5822e239a304c1e50c1121c647a88419082198c47093330bea1fdc3ee860903ca2142420c871266617d43fb87dd0c12079442048f5810202140f382610ede1dac3ee87eb0c1e4ccc1d286f10dee24ec47a93631229225634f86d891232254448490f8fba1822343c68708ad242e2ba84fe912b1bac44a48fb852a087a477c1e311c708e49ba88dd8fc21d82436c02b00320802434c1cb0439219634a84f090c3039c0014859859e0d1241cc0f50161001624e867e8007000c0024821874e4e5240bc8651e6241ea407c5ad0a011e763a88cbb0cd233023a8c66d0cd632da3a7c34904ca474a395c3a7074a2982381c61d0cef07340ff467580e22ad2300c5a50bcb136c2ce45df8c0200c22b5c38b258114661c1844d087d145631b939689a3041c90244c9899213444b481e512e113460f081e3130913264aa896103ce255a257c1af06c9117e33a80d70ced116e2f993750cda4dc2194c40508a60104071847f07020ca49e187a30f4a1e743e183ab0ac612c2194c40508a6010407185550ab20eac9a084b0842315542ac855d1a090406041805f0a1e068c38193c281a30e0423f845300824c2c40b871902461e941ed40bf81ee4f4a036c07d00f6031402bc01d07d9005631393be801f018c00a805700da003c05f8403019f051c80d40bf80c601841fb8d8b1cbe0ffc1fd8e5d1cae20842ef82108047052c724401580c6018402b806d0202005472483f701a202fc267840100c6406200ac00f028e040402b806d001e0fdc06880bf00c6018401180150652384c0c2845b0992033c72e83cb0a2a13f40ca445b801e015c03180610652384c0c2810107ee0edc28a91e71cb90ede2db81948653018402b80631b160404397806d07ee4fdc0678e5d0a3212bc36b93dd1ca24994030806300ca39341fb8023002a0f3430e8e4b0446216208fc1850ad5040602b806d001e0fdc080811f07fa0ca42f280630dc220840a390148653018c4878dc2823f0404031806100ae1cbc0368d8b11a20fdc410811e8203015c397806d07ee033c36b84770201071e38c874f03d504060368057019e0fdc0e38868819f018c22d83fd0802416a02bc00f026a0404430800f0e5e0fdc03081330dae0ca402b85e30bca39fc6c680ce80af003c080813300ad0ca636b83f70b1a0fdc06880bf0dae163c26c85050b66132402b4101820204cc007410190c2040400783f7121e034405f8061026a39ec41088d1099d040600781330201046e0e08912820301b420083f7121e218400781010e5e01841db845f1c2e1b5c28c93dd0b1a163c73784eb01de046c767886125021cba08dc06100ca39b414180bf004600541e680af015a181430e825302fa39ac02181c1044607ac3a8874f0e561dec08d82b105b60ca222fc3b708be01b223bc6190ca9117e1fb81c7121e008c00a880f0802018470b83f7038e243c93243b780da12941fb88610e5e0edc27e845f08ee160441c84d10ca920e61fb890f107111de27e840107ee008c00a86d710da0f3430c847690db1294268925288bf0fdc22f88610e5e0edc27e8869921e1b8223bc01507ee008c1e68091121e018430e93dd1cd609f4737825b10da129c434445f81a2008c22f8448876f02441fb890f004600541e583b7274e0fdc8e143b787ee0edc01180150796129423b91c291a3179437048bf8102021c79d4865830a05fc78e4861801e04d44304211a32a0fdc011801504224d6c1e54861801e04e4430421180ce018c2a488a10b720334108855f0aca246a430c061001e04cc73e483980460054407d19d0799177e0e386e08a33008c00a846d0a3115ae12d809480db15ac80b806c8ad7003c0a3806c895f174c257451989fa0f2a28ac839095f176c45f42f5830a037c04b42f18b6a4d22108c8ef0ad623ea0e3c023002a16b4495406d801e018403380631cb204cc73b40218d461412007c0d1001e02fc1fb84cf00da008417a405780ce018473a8e7b07f239da007c02100da234400780570dae145417883f7019f1b842dc821080af015c01080611ce1015e0e3802100da234400783f700ce01840cf84af1b2a3ac4757848b07f20e0475985e5019e015c28c8e2080af1c7406880bf00c2015c00f808101be0104394828d0512132c7568ea50896025c0be81812752399a067c06100ce3ac40318e530a2e122c06880cf0f560f8431186270cfa3ae228cc6e101a202fc23584ca895f234400785b900da008428a84af07ee1b5c10845158bca0bd2257c02105e21b8222dc06300c2395c1fc8e5c85eb01844308e3e85e301846c442118dbe08442f5411f87ee018c0308d8b1cae0fe472e85e50dae047a0e3c02100da23441fb806700ca018474c8e951d2e0fe474d85e50dae01840328d91023d0086033806500c6071c01090330276424a08fc2110dc100860e388d10042047c17885e505ea019c031813b1edd0bd60338dcb0dc10bc606882f1023f047c20381c70a31008617a811f0076101c0e3806d001e0fdc06880cf017e019c031805700424a1c826845b034e132c8af90a90896198c235848701ca092c7a991330512205c12b82c122710bd6468811f080e071c1fb86d70a32084606880bf0a29083e12d8098838f0ff408fc06d00c63db409d8f9680db234439786d707ee) (ReplayFast.packedGroup 6 0x4b8e9718ac8a84f17d432c5425a53a0b92a11c1e71e4d2cbe1868b2e91df083447747318f021cc2a10c5f70d8619a4260c20d0c5512e625c84c0a83f13d47339008a83b199437048b98abe22e2a0dcbcd024a33caa0cce670c1d505e164811707423c3aa0ac11705bd504e2b68559191d326e2b385551935504606285d0a03f356c2d592b302ea407aa07c56d192d5036085812ea81712b40388ed4a66f0b240f09336a81301440c9536586924d941a25265822e4992a03c49b089150061d091d8a76307349d853ff85920be23ddc7bb0f9d0f2e00d802f07954ff62b1856719554fde24d85d090ff003c43f53eda77e0d0a9eec5bb23b94f6e35986b90d6a2ffa9e6c5f70cd219629e4c345068e02349df5187811602341a350b9a792461c2ee90b8a793175c2ea90b4a31342dc8c285db23114efe16a82d700614ec6149824aa75f0e3422453a783c20b72752c4d91d4924be089892e9423079c5084ea58aee3a929d1c07102bd4e3e1a48345053a092a182c305063228fa8f1c2c902260c0c8f18188a6e31b2c3545357916a0b9246ec8dd046d4d160f3934383c229f245cc3a523ca22e43f3534183ce07945044d4f8de6353a643c3a7074a321a99bc30105b94cce02983cea64b0e9c9ab51e7874e13c68f387cf09e13ee67d28fb90c4e3ec2991c6c90d5121c607b8870a62304ac2a54f0f9e1e13da975c11b1dcd464e8c987e6a5c7079450d52cb874e181a476c4d511d94ae63c287e526e94aa616486c30e01232600788c8a50f0b2416e528591620b92940c8ed1149499678788f4a47f1f4c39a815ea47b04943e9873502b53dfe36583e70a81116622c8f7f0c19479e3f2900891f30c0447c4b1996561bb458c4a1183ca284246fc6f311bd474e37689e49a9b35c43768d4ca3870bdc92f88a4a32b1f9c3f487890fa24654171519d8922179a8cac69509e9464e3e884f6a26705849b450bf83ca4dd285dc4910891424e1d391d6a0f70e4c24c8448a0ef46148c083f922f541be3638644a0b71b2c3225017836e26ca7f7c0d506c90f0e2d983c30a09241e4a389170b76241a532ca650df6293a7d0cfa10dee1bc46824fa19a061bcc68d4f6f9eda1bac3748d1a9edb34743788d1e9a0f341c6b0c6eb0dda340a683cd1d0dee341a6adcd5b1ac21bac3748d5c9ac3356c6af86f11ac1356e37686f70de636125bac6eb1ab52dce7a98b730dd62dd27a9c6ed0dee2e1a79dc29304a13cc600e82008983130406c4f1d8b5e4aca767c57b1d4b1b242a04e7f89ea399e3e887e69ccb1a8c34e85409caf204471ec7810f960b7c70bc69509e5384e36b8e709b9717d43044dc39a2e19b46884d8d9b1a0c4c17f8a429b1b296c1808bac9b170c4c17f8a469b1319ac3378cb8996f04948f54c7f8cd619bc6894b238cd619bc5be4a6180620b5c4b8c4e50d5125867e78fbd04463eaa4a7d3a31d69235646a88d89283250463186eb18c1250637786f91a391fbe3348d148c530f64314465d8fde1fdc32e490f92821be437d890e9283250437686eb18d9250664186f718dd24fe49f86ef247d1d463a88cbc927f31fc63e493b897e16142f3493987b23fe2497c305114924ae7eb8fe30dca3f82493d23d0dd61ba46bf4925924a1bac378894e924b251c37489409237246c37586f91699246e5c386ef1691246637486f1170d245647486eb0de22e22489cd4f0dd6352a487cd5f0dde31b247cd0c109ed23a65c386e9170923860e6820091bf1ba45ba48d99f3e3ff42ed900291ab153446a85d50bba42fc2778fa091ab23548c985d7217523562778fff0bae3e72463c0e9255122de32f8b22912312749d741018916040208fc0eb023d21f636d92ea90f721f443d42b781de0ada266c495099921de0749322901b03a4406420f807e083a439c22d27b521c614a93d090df068c0b4432186424a120f4c03903d121ae24693b090bf038c965485189aa41ba120c28b048120260768808900f03ac40344438912110a402c485100921062d688b684c316ac13047fd83aa087228cc47d0a310bd601e82f48ff716dc73247f9820e4f223eec5ab26851ef608393108f7303dc971477381ee20023b7c0dd0ff11a1e16783428d0315dca0344578c4e000a130c1750b3d097e12f89391122097c130868108961b7c3328087010a1a1c4a184570f721fac32e85f70c8e24d23b5c49f0a4e105222bc6871286021c040845908ae12943b5876f0bde24623b7c4a70edd1dae3b588f907421dbe32688d88ed7160c2c088d9094e2462343c6e912911a0636f80870102198449393330ff61ef422c839d074e0e8c47c88d909b613fc2bf858312321bcc4a1425f9122097c375893e8cb71bac37c88c684bf098412f8087010a196c99993450d011a0e0e5921e8d0321dc330892e8cb7098412f87f70fba1bac43b8661125e17d4304886684bf021c04080850d02196c3fe87fb0eea1ef4343825e8d03020404286810d06097a340c08701021dcc3de868108ad0986043808504c2198432f88e111ca21ac3b5934511d11dae04080850ffa1dd412f82ab10a109861308081010a237c331886f124e24943b5825f0556217a3b5c087010a1dac3f59345125d0986040808504c21dbc49c88732666079c99b87fc8edf198c4724261908221c4040808503ce09843b587eb26661dbc2f989350de2)) (q (ReplayFast.packedGroup 6 0x54062178185030216b427d85e90b2e38a40aa8f88a9ff12449d754fd8b5a17bc35794fb8afe53e62c0847788ee1b82a78c01929e153de93e8687065553d60d6817aa9e706c409853f382924fcaa62d4c5226238ca9f9c14d27e510be2d6804d085e03e42f7857f00f553c601683cca31304cc09e8eec885f16b4026807700f210bc2f7443581f210d285cd0b9231126664cc895f041a279a14dc1d30536487aa77c6830096030c8df54eda9a2087c08580d3025553ae36386c929d3087c0698130a9cf04c409780c1003201e2997c49907260fd2126d32f07ba002c008824ca9cb539463781b7137153960dd81b513d946b614c926f23594b561ff92d4a9c70e34a0354e1835e04c29f3c11727cd46762e2919d0b35537e651868724fa0dd2a6ec1191149536e08a84f6a9b31a9c3508544a9af13942a354d580c64f24083803090c30a0c4304d8b9b1653541808313176153565a683071675534e33182bea51b03bc946472380b21c8aa68d1f70439533e1fa802f0439533624593c2a99711fc28993c2a99312141c283daa98f040c0cc816687570e041fd84ef075553160a3813b1ecd17962d385e48f5b1f2c3d654c3827640b2a60d2411cd24dcaa5fc0e700e54e560f2939490a7245c42986ed122d52f68248517229552ee8a986272295146e26a851a92433a543138eb0922f245c3758920927716bc49d445b8d76116a08fc03d023d0ade14382b6a88316bca2054718b5651c29a3c65f268d083e070820ea1b3169486c41738b5605ca9d2c5a70a0d034602d80d088eb0b541a14427884e4e92239c4750dbe11caa5cc2bb05720362a5ac57f0bd1526616982eaa92709f413d82b904a14fbe9b092fd08e14ee62a3948f0a894da607880ae86db0db489f8371216d44c60a381331ca144be1e39498a25b43bca5a90fc990b4ee46424b4ba20e089c756432196960c84a49425d847e097286cc5c326d1435e0a68e7127de38d2511ca2514420e8451150d58b8617a27a5c3b509ba14124b8c6cb12e13d06045808d06913cfe89690d504b63cfa43dc87b225e3d0412d90d69e873cdc8988f4b04b2438279bcf3704aa096c7a14f379e6e095c86c54b786a60d4456554b58dca43ea96dc34f167505ce0b992daa5334a642cf54b3809a01ea7abd0e91eae096c89d54b1a26a3d3c12d90e290bf010442f54ab8dd252aaa57c2cf05d552b60388ec8a65b00ac99654ab86360c8c51840cf819e3e7c72094a982763dca067d4a7019e397aa53c133026a39f285ed0bd1d92051c7fa549f9d6a44ec1159110a9270c6c1918a1ea7ef4fdc2d0548f893e0fba0b5c16b031d522ea4f8b2aa7ff1afc9ff53b9989a0d3c60551c78b56471a8b8d14f22e21b948b951c789d205cc8e394070b41471e2d5948b0b3a11240b991c682df05bc2ce4c11a9263faa5d7d48f175d2e2e1a88b8a94930e2c9dc4a3587165272519ca49146628d2439cc111d0e21cc86654a583c208daa51c1e12475528608586a8a93f360c11f8c4ca93b0b441698030a9330ed4a4d527780a249daa07c0d507dd14c629885250d513046a4c8c1094930d4c1ab8a48983f15a42b78c90975f307c1ab8baea7fb45342ee90a49a0b4ff4a078d04a9373d9417682d10061526611882231d292e461a8835317214ffe1a982ff27fd524ea499056a92f453c89d836f21590db61b5836d214552567568fd7028e4292a49c1351d81524608b8f9ea827158ca094c11a20621cc7544b4b96960c8418b8a5c86133044184831d148930465d7830d14b92e8660883571741523e1a98351173552362d892b2a8931acca24548b8b56166a6c5ca311b16297aa44cc09069e312aa41c1090a8d4b6e274859c967b0d5c59e4b2d841a2cb22afc55f2321328e1ac92da98bf16c43704c5198a2159c6514c5199fa156c64c4c4f989e159c6284c4f98be156c6274c518aaa3142651c5551945327664e9482a8f751ec2b385551941521e68d85551a852bce2b4857115e55216a4286ef0dd62bb2a42cb290df22bc264ec5670aaa3272a41ccf70ab6324aa40c9410ace1554a3fcc9f28fb1bac651547b99f6156c64b54799eea0b72a3bc54725ca1502a3ac6b30d723022a39c6cf0ca951c60ba85a0a8df030c0608364a8db079c0f28a18a8d716c42f4546987160fc2a33c6cf124d469e0f191a70da1519609290508bcf15e42f35463852e0d92a11c2c9284550fe40886d097070e9ca1f48f18af223c25c0cb8117055186235931ca8bf1bac5b3545d998a1bbc62946298cd218a2a2dc5c30fb9516691284b4a8af2c9c0f38b84a8ab331c3758cc2a8a7407ca28c5b10bdd513e2f7944d88d60edaa25c1e31569512635e86bf17c5511e1928376a88b1ecc3e054438b62063a5aad42f16a951062c288f0a7d316c49f4541d8d625072a1fc3a51915130e36b904a8977130c25d80d8a87b16d42804305860a0c4459a51f1839a47c29cad39505b917fe36586a90bbf17fc2ef543b805e07fa5a5c321169550e60f1902ca34f469c9d94913922650de37686f71add50d65f894338dd62fb2a18cd2b0dd6349a971c1e725c532261d383a5191150be164830324c920867338820a72b22c49ca51a18fd21d948d046978d2e13d2a16c0bb0fae16f2278c3a50ace13c2053c0a7076d50561648303282950ae0b0818ea8530b2408b856320e5) (q (ReplayFast.packedGroup 6 0x34142b88c1e90472b544114ba9975231141a78bfe987f2fe463a834f187d305e6428ba706ae305a642c35306a22e525cbcba906a60d445cb4ae38a5a148c3544acd95c62b3456e835715e12b8ea5b8adb069e2b8a29cc5330a7247da0acc1591cfa42b40a0901a82b345b40a1815920212ebe5d78c84982b2e941ab8c149ebf050c0a781551ebd4a4606091bea04b409412c82551e09409677f8257204925a6948896b022e25a2948c113022a2afa0b7c5ab02dd0db61b69496a02b4a440a98141202954ae9c98ff288a354ac7fd84511ded54ae229844d1de925ce7a18e4f12e5366e6cb924b1b3554a635686b103960802a93c47f0bba0ffc25b5525803a0fbaa91c05307a1492e02886ad0d5e492aa90c7c10f661102925c38d2495547e35586b1065e0c846da551da44a12caa8dc34903560d0aa51c9cf022e261a9f9c117022a263a5c9c35106a62e4a4add3f3037606dc4ad53f394aa06d44af506ba0d603629dbc10d02f526fe9db89cb0ace26fa9dbc55b0aaa26f25c5c353171530c65eb8c31069e318a61acc3517ca0d3c6335359943e4d0452b414d829a435c9f98e2b026e392294ec0f700fd4a6607b807ca42b13542a984f29c9f205c72751cd8112022c8e6490b8776242a8d4c57f101d41ae06580c7011e022c94c4f7984b2095c7d44f218cc646a278fd0a502764122713c6c5024a4eda046c089011a389c13c488b91163de278bcf1f20d6060c7c54e278112005c04680270cc2080413a4165a9464a7412e416382c6059490a4e1f83063c8270ecf171c4d386670e93591c32095470f535984ae096474253478ba216942d04f118f4a0f72751c7ab1e213a0e046808b26b1387670e8e8304b63a8a1e0d3f505c10b66017802d05b100862d983c100424d1aa7ad4f50b35111622285c50b35546607980acaa2b1bcc3788becaa1b1ab4358950caa2747441be550b8d5a1aac32a52c38dd22e1a43ec69b004e023400b80891e8221f44914b7181d2039c6fa42158382089c10a4b13aa162d72561ca2916e2078c5614a9180a64b0c1e74a1194222c4c0f08a90a437486c544550d84da07f216ec69305b94d169a286ad0d5e543450653458d5a1abc9a2550d83ca2bfa0a8c6ab0d6205440a5832b1b91542e0f18abea41f52e41bc445d88ba03d4a854607a41e181a4c6c6dd131a0362a83c6eb19f937e614782831bf153fe0e094fd8506084aa7dc0110425492e23083d088cf119c994484b81c65324227884a931b172492543ab93aa045c4c64045808a0eaa19dc23f0675130636184c0a9f34914a5254c78fb61dfa981c6af2605530e0f2830105923c9a9aed35d0c8952a690f81d505d14da629391c4a6bb0a8498d52b7848e0d22938c1ed0cc943d6745840321e944c600d92b6a0eb0b44174507181ce03ac0778e7a9f331b2c7cbc52526353e1635785a70dc13e0e36f8278809301249b44adf809e4d7a55ccadf157207945034f0d86ae0b3419b4979894625e256acf0d15aa060c8384f7b84b603843ac877b24e13ca62da8504921713644854f0d830a2b5260cc18502fe3c325d4cc7b18320d5c5d44457891a115a78ac0dd00e53c460ce80ed0e51398e14f82509cc3124c1f94e5b9cb6060c0bf8f289cb73c540c290749c4f389c7794e59966a3b9a728c01d00f1393e77c8f8903023e7a723cf8303023e5a713cf9903023e1259acf7b03023e3256acf2502fe3c4255bcaa1145e079c50c49c583c2078c5bc474b8e962cd40f08ad48e9707940f18ab68e930d5c78941c7807e096c0e3820e88ef11dc3a4813f027a3ad23a4c4771ca6055c72f456b8ad6055409d90468ad715ac72844b5896a0554a61456b827e3aaa25ace8d027e392a23bc15502a604ec828402980520f32217c6f112e9109e37486f1140106f621485ee821f0764124403d885e16b423b814b007a17bca7c85e8807b11dc21794fd0266271444b810f0bc61daca79814901be02441b485d31cba396486b847f007a06740cc8e551c8e0dcc04580fd2262166472d844f05ea1c743e384b1096a003c34291c11cc500f601e80df037a1d2c39b8717012e113c72d859926ba391a087c57f08ee052406f842f29fa024498e803d0ba60da409989c5112e02042d686af0bd615ac2138e611cb2435c0cf805f091606f43a587490e6e1c5c3d88097012a112ca638e4729fe389c727810f1caa0a441428e63298a125ca83410f83560d040874e278516095c72a83732989109e44b85ad0bd613ec23b842f026627147139387084d390e015812e9c4f225c2d685810bd253cc0a58e5e938b051c23bc6af0b5a11dca7d85ee88ef10bca7e8091263a11dc71385ad1c8617a42bf8581138a270a721c13b0bc6544c0aa8f729c4f545444b85ad0bd2390c2bf856b137e38ec28b8e27270e180223bc5ad0d5e52a4a86858107ee11daa54c89707ee15ac21794a91c7618042f181551ff154562f195132a3153e6a8980cea95310bc1fb951529f2178ca8c8403295154667209517827e389aa8ac3f729f2544e44b85ad0bc606c428084df025953e62d686af29f217a2a88c1d3251554362d6950caa1f0d9c06184caaa1b17a42cb8500aa17124426555098c661aa2a83c6e108ca4b72a82c28d0f6154061c2848507b953f62d686af0dc253f4a80880f0bc616b423294ff0b35540e06080d50995) (ReplayFast.packedGroup 6 0x120477d81b127a23b7a02bc3d71dee49841ef8ee30eee384402b8eef035e3b7c0d483d71dee49840018ef3024e3b9c0cb80c1027e3be4211929525323b9408d8eea80af0f5c77b926107be1ddc7088ee300063bcc06a80c125163b7c08084230a5e015a080c1b102023bea945c1271dce0f5c77b9261051a000c77980070a1253ec8b641a987ae3bdc93080031de6049c77380d5010e020c05b8ef51dc20e4c0d481ab035a3b7c7778efb000e142428883ed08463be23bbcee30eee020c77081a92a851dde0938ee70eee000c77986011dfa18dc1eb8ef724c20f7c0938ee7032e1c7c1168eed103a108440c526181da3b8a1efc62300063bcc1ef8e11084a000c77980d5018239441f743df8c46000c77983d71dee049c773805d032e035493083df07de4d841bf838b1dea3bc404393930076207491487230f3e08b41d68eed0c0a4aea930c1271dce1dde146877687bf0f7c40e486ba5e63bc21efc00308423bca001c3d71dee049c773805d032e0354069847f25163b7c0d781a903623bbc7708efb1dc60a3404180ed24521e944358e1108020f7c001850f1df24af477e92612a654af643595468007049c773928b1dbe06bc777828d032e06a4770808307ae3bdc77180ed00ba21ac708840108fe48a43d294cb0006189ca9c8efc8007000c1ee8227045a0e047728eed257a3bc2a9cc0d501a649821efc1271dce4a2c76f81af1dde0a340cb81a91dc2020c1eb8ef71dc603b402e886b1c22100423f92290f4a035406983de90d721ac46852d387f24b4a435c3d71dee11fc9458edf03523b840418197024e3b9c02e8ee301da06bc777828d24521e940d88efb01aa034c1fb84391df2143c1efc3df10d6188ca9c54cba5163b7c0d88efb035e040477753d1827e3b8a1ebc3d71c2210dc468c0c100f90f5e1eb8777a7a23bba1ebc3d71dbe3b8c07281a91dc2020c0d88efb024e3b9c146805d032e03540608da10c0220740a98efd08663bb426786d70ba6532c779848b01761ec43eb877711a23bac11588072a931bac2df48d18866540c06a80c1099e4b7c33188d0a7a306bc7ccd5431dc53e5e0ec82509c87094419881688c8703ac7714127824e4f4470841279c86034c6d08601103a3bf410f81270c863e5a721ce431f323b7a721ce431dfa551e3008e109c87390c060801b237e3b8c708954382763b7a503cee91dca3bac13a8255140d53ee06a80c10846015e02b8078a7a3030406993d0a517550c7cccee3018204fc03e84391df1390e069928a82030304069881d1c2246fc00d8101243e3b9a080cef91dc604fc76f81a91dc2030414681008b83143ca6685c10fae1e9a080c1551c2246c4778807d084a10dc7798ef701da0402300c601103b3be40aa8ee28c033b8c0698da102763b7c3008ee7043e3e64093460181aa390c09d8edf02a63bb436b94cb1de603940cb8059035e3bbc14881a91dc2020c91487590f4a06c440e94fb0a1218041fb9533885a54cc1ee54fb90d60f8403894fa8c031634300858aa9971084297841507da16342c583950b5a141240ec6230c4e20747794e43891e390c77d81b12721390e246848f090612247798efb1dee3bd420d93688e5b46fc708421789420fd20e1c1af0259049e721921e801b11f41c184408013011c1c0847f00be1f0c3d294cb27860f7476f85090a1e188c77d822103623ba404281c3002603fc0964007834a016c179800724521cb43ac800d042d001e0038009024d551603c8e10a9430424a505211a42201caaa1c3d71c21550609d812b1dbd46be24091aeaa7f107477b553d827638428b6c13f1df1107e8b6841eaa77109431e938907dd549e00b808f017a3bd403c84371dee109492a8ef2a717018407b80d8851702141459228a5070a0c1448eeb25063ba29c2c38f27154956a5b9254a707065c0cd81991dbe3b842959384a4ab03b402f847d010e0184a9d8eeb2a224e0c3e19229033a067c0cd81991dde3bec76f8ee1020e54f4a9392551df154f604586851dfa4c5c8e0553baa763bec98993931de203dc076847d017e46fc77c801925aa1f0c3d294c92996142476f81b1025954ee989939301da11f42ed84b10f861e94a64850f017e3be2a9cc67d1df94e0e3d294c90a124e0c0cd81991dbe4e1c7705383aa22017c043847d01da1c843d987b10f7e4e0c076847d1df24b549c99537886252ca9c1d2090a323bc2975d3830c4618f4975551184fe0a0414182871dd23b9ca888efca96f0fe4778804d296d54d61988366aa670e04778553181d201caa97c25504460aca03fc38507063bcc778841900fd41960429064a80f088c1158ee51c22464622b91bb1ded115e313848d01de1a1422b8e1124663be4771952707fe1f0c3d283dd07be0e148c8850f1dea501c77d552d8c4e12343d2875907ba004400a54b787ee01ea22bc0ef051e08ac2008456a92f112c22454078332166477052699dc247b60cc8ee2a323002c143868501de11fc02f872924d21f1c25b844b070a3bd41bf94070bb23bea751c1af026204ac29580191df20ffc2018ef7258e38423dcd299084a3bcc9898ef101ee0214147805d0c4e12341c08ee30f723bbc03e83f7086e0f747518ef6a2db007496350ada3da306a317c6350c5d341620b8514990b027c0ca4c1f983e3b242009190983f0fe41fe8ed495ab))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c70840b583423bd405b8efd024e009400f800300fe036406d80b51dde02e477381071dc2042c009802d0c4e12347718199034614fa0d0c0b71dfa1224012801f000601fc06c80db016a3bbc05c8ee700ba041c77080830212004c07f81b91de606840888440834302dc77e8489087a009400f800300fe036406d80b51dde02e477381071dc2042c00980ff03424d1c77d41b9816e3bf405c8ee70c4e049c012801f000601fc06c80db016a3bbc05c8ee7020e3b8400980ff090a068477d91ed03473a8c12641a180ba020c161412780fe042c084802d1b42049c7798813084a108440e8e10824f009400f800300fe036405a8eef01723b9c05b8efd280e3bac9c58e11045a3bb41b9946e816f0424085807f1b4218bc33e407f816a3bbc05c8ee700ba041c77080830212004c01280c508f6068409381b900fe3bcc1468efd246e128c24e8ef71df63bd40d180b7275602ec3df87d70bb2552425b428d9dd2501c77587b91c2208b4776834925c101fe0dc80b91dce06840938ee9038a11ec06280b51dde01740838ee10106004c07f849f0932128477d8ef51dfa068c32b87290e761edc198844300fe3844116822b1dda4b8477541b9820e042c0dc8ef3093e12642d141b9851a3bdc05c8ee70342049c774847b016a3bbc02e81071dc2020c00980ff000606e477e84a308833bec161c1a30176487422041b9838a11ec0838ee10026006400a86270ebe41943d581a303723bec1c2849b1de90a360d081271dd211ec06280b51dde02e477381071dc2004c0128493246e12547798efd1df6189c0d190648343068470880e581ca3b8a0d0d2611dee3b8c07592fb1dd5049e0838ee123da11ec06280b51dde02e4773805d020e3b840418013003202ec3939229243a48343d281a11dfa0a3424c84911de63bdc31381b900220e0400a8ef1280e3bac98982c3024e38420dcc47b018a0f743ff81b8851b041c7708083002611ec05c8ee700ba02ec90e81a11dfa48a43d280c501fe00640158ef504a20cc44378efb093e12547798ef70c4e0e1493583dd037338441fb8078834303fc01584a31df60a3443740b5820e3b8408480ff00560d3405a81a1243a16fc2518efb10de0cd40dc45bf816a042c0848da10c5e19f405a453f889216a42ce42179122085a121c53b042d068605a8243020e3b840d080b91dce0174041810b0212004c0168da1017614fc77d85bf08fe11f47798ef50a7618fc99745bf805a042408580b5020e3b840d08083002602e4773805d048602ec012801f000611ec06c853f1df61d6c1a6802b1dee4a4c07c8eeb1c2208ac33e86230eba06e229fcda10902122c779863f2a7e4e5a121c01f004a000c06d926101b2125c77b40b5820e3b840d0834d021203fc00f80250056000c77e824301b6498406c8ef7092612542488ef31df63bd437280b50f6a20140dcc3631dd102d69308ef7092a3bec05a921d0fae059c2df81b91dc512e60848107091e12342448efb1de63bd4088932e84873bf40838ee103420d3405c8ee700ba020c084801301fe00ac1b18ee9038a0cd42ea82430cae3bd425c853f017512e60848107005a007c012800308f6123c241848d08923bec77b8ef30972044496045d581fe1d9c29fd21d02d10d8e1a28250851b0cc4128427f9b42000c09886cb2a11004e009827f017300ac90f40b7880252dc708401384fe00b400c801f004a000c773828f05063bf4775801327163b8c70880b9277e19e405b82899b4218ba05ccee705063bac001802504fe004c1468eef003e03641448ee90056476c15d8362816f042caa140139dce0a24774827f005609441478efd093a3bd42508ef3070a128c77d801f0a7e3bdc1448ee905063bac1468eef017202dc07f802d0032009419893bf06823b8443787390e7e1edc28c8ef10e9e3b940e0801300724c4c708453f851e3bf4001849725051106a9a886e870701642ea854d090249840019391035250b20ebc3831b4214e477d81d503ae2b8c77c81d3005e006c22083ef084a384427091f70a7e4e42220cefd1dd2031424c83e51dea195caa285d508164c3c6534383805e0fd4997821707e211ec24f8ef51dfa3bec2208ee703a63ba432b8421084a105c77c8e111de24e4c2ea83832a42202a220c49f1df611ec2204809833e46ba220c3f70842109420b8ef91c223bc49c985d5070600ec40588c70f82089c3d98ee50882073432b8ee88f4f107496047779dce18e411045c1845652fa004c5db033e3bcc23f83f70eee188c3138ee7087229bc77c8ee50b82002433688088eef176c0cf8ef3070211fc1fb83dd0f4e1f5c21c8ef90a1e16f2145cef11de60e0423f805f011e0fdc93080030936206477e8ee30eee018407b938b24f249f414b8ee71dd23bbc313819d1e220a2a3bbcee3094a38443bb843a9033126c252800305324e2c21d8ee30006126c14c938b1c221dde09d8edf0ee714aca7946018942000c14c938b002e1dca1efc5090b790f5e3118439103106a62848130824f0dcc77181531dd9040607c807c80af3b8c075938325d648cc77240038006384402b83f711a1000e02b83d71dee000c77980d5080e3bc497986370c023bf202bc3d71dee015c2408efb03623b7c771953d07ae3bdc02b847d1dea120477d80031de6040477c842326d104061eb8ef700ae) (ReplayFast.packedGroup 6 0x794398d2b905c91cb6848902f02763a52395c6190ca11c9e192872385d21a8436c471f8be64b2a38dc4e129a11bf63c482e087ab0f542a3454f8a9e424a34cc5b5032914ae29593868cf3322464a83a31999195e18b90728c871ba4559463f8de218be3758ab48c031b3c6ad45fb8866131a2ecc17506cd17560898117136116fe16594788913019c51a41db8912076c539453d81224094811825b207112e604882571e7d124618e830d1739123e98083ec83b7076c24483a114cd122639581da890f528c08a811316bd11de1a7835718a9064e027819288af08fc9e64443874e507a19bc6590f2e0cda220c67f25620d0a1f0c5fb03ea08521efc6d7295d0f5e169812e82b7044c181815b0e6222921c1d30107e10dc60f29356869707d4198c6df225e24dc17642c397222e8a15ec69923710a360f2828d05c90ade15b82bd1cde089c84742bd8462088c73642b7a10239ac115907e82cf010406f81810e36059a159c02b003207fa152c3a727290a36458860a851716b42f7427f84fe045408b898a84ff274c0898b628423084413f85690ade33c2144c9ff02262e1213fc2111a5208442b18cfa828b1ab40a242679db63b743728ec0849b307c2038ecc8487198c26542418a4e127c0eb421781f646da0acc47702b108563308620840708fc78641eb859249920ebc1b30ba107160f982ec837303d405541a9a00e060478341a381da4bc20d0c0f304ce4e7a0b4d3a926fe16ac642412784ca0afa08dc38b07d9044601d84072a61042e31b93a0820f014c30e92bf270902e62658015237102de14982bc816b1004a984057844e070401c953103d61d4c3884003800602d2008c215001300e4908400780f24e24a924003800e3bf40018ef3084a145400e807a8007001c77e80031dd654449168ef724c23b8c0088edf0336016c23f813f1df210e48c494b324663bc477283f9001248a43d283d701750026042884d1dd2088c3bb400780063bac77180111dbe001c8b68ef3245a3bdc05c8ee7280e02da003d22d1dee120c33380031dd6544493080111dbe10940048ee700ae021404380831dd23bd477091c526c21424311800726623bba02bc425245a3bdc24180031dd6004476f81071df64f4402b8ef8820f48b477b92610906004476f805b00063baca888ee303361ca43cc84250d0a176c37e81071dea0f7c8e24107a45a3bdca599392801348b477b863d03ae0872001cee32a4e03dc0018efd001201f2001d22d1dee3b8c0018601020e3bcc92a8ef480134c4c778922d1dee3b8c2128ef30012495477d828b1de9041e24e829927150046008800302550396025807a817711fc1fc92a4817310e477192551dea11fc05f807d241201ec05c8eeb018a3bc400e87a507f21f0ca4b928c816f3bcc34282871dc6498405b8ee708ae189c77293c10eb21dec15b82b3100e54bc1b4837104a63bbc77482031dda0cf436b82ed065d02de21c80b70ef61e9405cc47f00fa482403d80c31de2006c1fc83810436188c1ee40b79dc60adc1b48371258a3bb205ace111dc60044001954080ff0e2c682401f8996005407d8db6802b132c2d784ce8027067c9d5401180223b7c00c80131c223b8c09f91cf1df1004e7cc8011802603fc01681071dc2020c00f80b700223bf414c82a5053e0a8c7758eef1dd23b9c321833500ba005403f8ef304863bec10b8ef510de121c90b407f800604c400f80111dfa0a8c773829f1dd20714009801901860a64775807f00ba041c77082a51dde0cd43218109069602dc041810b01fe00ac6d08a0702d21cf490e87690176090424582531df607fc29e92cc80ff08ac396401580223bf408581090511004605b801f020e3b84041810b0212004c6d080111dd60a4c14a8ee91dce01fc00a87b91c2202d48e58ef2816b3b9c02e848d01ca1c8200ac07f0eae007c0088eeb052a3b9c02e81071dc20a4c77481c5016e020c00984b90e4202d477980150f7201bc70840b5803e004477582951dce017405b81071dc2020c009807f09721c849308ef701ae00b4486407f820e3b8400f80111dd60a5c77782931dd20cd405b80ff0e6e05a2008c0111dce0424085802b04fe0872008c01f01860064008822b280e38444008ef28023190c05b801f01ae041c7708083005a01fc77d848f0022384405a8ef30172188c21283ee817302d477986430186046c4d28ee4816b190c313811b23223b92008c0b700ba041c7708083002648a43d28727241a000c05a8ef30c4e005400881a907c102d605b81071dc2020c009801f01ae042c084802d1b4202d41fb8812816b1c7c3918623007621aa03fc02d016a120c2468ef700fe3bca05ac05d0c8602dc00f81071dc2020c0858109002600b400c87270efa483405a8eef0172384477188070d0a4b1c77b40b9816e01740838ee10106004c914801f01ae00b400180b91de654b420192ab1df102e629d83f507da188c1fb871e816b035c14e8ee9038a005405a8ef2816f041c93440b59b4214ec8e583f4803f3b8c05a8ef3016e3bf4016801f091e120c77d8ef700ff14ec3d3401f820e3b840cc8111024e009400f800300fe036406d80b91dce0174041801301fe00ac05d921d20ca390c7744111816a3bcc0d08ef500fe041c77080830212004c0168623265e0fbc2978111083a109477c8efb1dee)) (q (ReplayFast.packedGroup 6 0xf8600783e08bbf003c2ef45ff801e17fa198c00f0661041e0078106931b003c4c650c1801e483a835c00f20d529860078a60a11f003ca7b5065801e4fb280ec00f29713d1e00794de9947003c6514f33801e5272726c00f225d12ee00784ba9c23003ca4d4cb3801e4efa5c1c00f2791274e0078f46928f003c93e4925801e470248bc00f25b1241e007929291ff003c8d540d9801e036247bc00f234500c60078030863f003c18f47f58fea1fb2475c8f5062a430246dc6632775235ea8190de919b4c94a1f48c98cc64aca460c8b11ef922f608b928484bb4ecc12e87e8915b04249024459887a116244ecc97170632ca44dc65f2379223e28b8ae2911b528409646298bee18a2443d37d032921fe32f85af277521e68b191110c4e45ca42bc2c905c1214e3538e10909f408c176484585da1a9c794484385da1a9c280472f846608b48694681844636421aac663089107ae166820906aa0bda0dec65f13a5033683282ec80cf15a408a8ede80cb3eec71982271f51003e00782fd0e5d018e0498262801f003c4924061824a22f2007c72f019a003c460832500ce018446688c9113607ac43f406180ce03344608325128e192c0318061110e22344218879041a236a031c84f11d6236c44e406180ce192c4a3806300c2045c03288570aaa033a032c06527f63f1a033c0cd10a62304192806700c615ec364854709a6235c3268681111e23dc0de8117108a22b4449c69306e1223e44786eb112523de16481bc8d0323dc37588fe837b018c030811705be1e1c3e884f31ebe545c79940cd8d0206f448b80cd0dee241a0dec8d70b5a160c0de8f7a91b701940318125206e01940318061024a407472648d7801e235c37588daa10308347c6507f8aaa475a832c6a7101d40e62d393548ad70adc2b58155027e12d41118e4ca04b38647a181430a79408e3538504a02b145c81b4f3380c601847af8e499c9204e471542dd8fc21e0416e86089e5f3ca478bc6a705d53c2e80a8eae928f161442948c5918a439a460c8c10dde230437c89469d0b08a47424c278d8e1b62462c62721d9230646088c4984708c474e48c18dd62302610cc27184212ac6114c27894e12b46134db78b6a141a6a7c11524292b0e92f82fa91171ba46a7477594222b0a0c1c775111505fe0bf818303023e720bfc00302fe3cba3bacf17030a05fc785425d8eea097212ac2551e651f5e3eb81191b6d401e3748cc29e3302040438f188027176c0094f9996520aa4641467389060a1c34286729f070aa41578b268d671adc359409988fa113c258922501313dee2bf8f598b5a141a78fc35718393c0e1c08f029e2b04cc8624f1182663f526b6cd710dd635b2786d17b23023d6457191849e0f19a45574f0380be12349134efd8dd21bc467644e98d5213a427380309df744e4289903e94bb11fc241847d232d28665588a19055a297225bc4830d0a12da77cd2f701ae3b9277bc46d2651323e0398c8f006e000a24ec49d0891001e212953b0c7a00bc00380c304352b8e64d9327261526be041926c802711f4076801325410cfe0d5833f276d218620088609327030406a84ce932326444c989ae8c1717cc0f2860a95932b8c51881e303ca2b2277ac12513053bce375899e9de3280c37589fe9ddf21446a14eed9a863bae3758d469dd33de40014ee7a09e04cc8554085810a0a049144ee581f6133a3dcc1e712951ed63dc87b4994f329c93f94c89dc70b94770d24504753b7e1d3919325950c4e0f292b9062510362a891d90f5a1032499c48f0c890c4e189893287730ee43294edb8ada4e8a765c38b291d30965c58c248053005c0144ec7a1d244ec111911093af4fcc4eb811316cd3a8e029861d254526464c889939d4626e41ab89929d8b13649b54b6587ee01ca1d5c3ab022a044c5b24b43a5b62d0a751c351069e268a734d14d226a1a148a94e4382c248e270acfd7214a04cc8244e118d42151a6dbce6905c530fe2e185ea982f305c61f4da18d421a6c3538f969b071bcc3788d26838704240e14d75a9ea1682359c6b90d662f92682d4490d8a302a678c5a523393336241928c974700ac5d14ca7890a3852006c44d001921be2d6886e857b16bc15e4c9b88fe4b4a44cc6631131324613591f0888b16942224c8f806a3c52644c50f2999307e2ba934c88eb169c99f446781ea119a068c3f901a1074e0e98474974700648e34ae385b64b8a539c139294d1d4e3a9947a91e316bc4784a6787160e542824a3583fa08040e68f82940f16bc2f7429f853e4cd2126c24d183e100c1ff83fb1d8d09361268a07081210147654a07a31a102c762424d849a463a4e9c3b908e11fee21b84310ff526c6150821e8a9f17cc2a78e672595027e04f80fc934b160c9b349378b2e151a486c14d11a302fc1be4891859a22ea437c5810a0121ae2d8937706ed21361d294ac903b17cc26048198aba5192403c8390bd520163c587c890031abc9b6424d849a46623ebc11909ed1ee63dc8d790cde35fa3dcc66b0cda35d23dacd7d1b0a19a46c147979e3e3ab23bbd0b120aa04ec75c476984463dea0b7c5cf02dd1d9e0f081e316ed1d6e2b48cfc8ea715c42ae8569191d1d3ea098c9b1922156c678453d8a7a4094781473fa7fa453a39ec5f926e11cee106812505f5056e092815a8e73087c15083428e6f) (ReplayFast.packedGroup 6 0x27f637b8d2893db1d3c5588cc31aba27fc6a18d1b00e206dc08a923f125927a66ad85870eed24fe6c48cc4926304945f748db93d21bac4f648d1836648bc0eb484192f24d7205fd44716ea0df2030c93f017e249c192864b122223442a687270db2193472688690d3e210446d8c0100c234f246dc3250c962444468854d0e4e1b6434f88691c9a24c446d8559152a4dac218815892633934540855511b521062a68d37126215542ac8d111aa247e442085ad23e249c49dd48d1864a244432588d1155e393422f905122e627f43368c05024a35024fecbfb024a34da468c3251222160c2c288d11aae27f46008d3d1a2e36042dd885091a31614468406180c22aaa540cbd1150233dc8174a8197a22a041068d1096eb0bbc9138b61104527c675a83fd22c502fe49f80bf13e232fc2b3855b0ada346469f88971ab127c62a683250e4e3e0472680e502b102fe49f892713e202fa557c3251f02393460094651a792a7630d8650817f02fc6ab86ed1b012a565f58d51152a018469249f1817e234637b8b74817f0c9405f87778db21a8417547518ea2330205fc32511fa160405f8c011a2e34f465e901709aa049427987d30e6a05740388aaa88230df41bb9273052e4c1a05fc41108be0c9447e8e4d06fa02fc3bb88d111b71bac6a04777955e2a94336877691a31ddc3ce80711ca604943758c0488230c9447e85811c9a10445e88c9319ee2a0403888d11ca5104632388db190e337c65789f1153a12a40388410990f0c94323858111b60f2447e8e4d190e0df405f8f0a91b716bc192837d06ee236c97782eb01820b3c9394e7d822a1eb62f98ede88230e8408a84110f5a13da709ce131cf910361d083d908194a0e34884f4898317dc33784c09e97436498785c31e513cce33086ad27c5213e7a5884f078e38421a5c34b127a07d40e293531e960f1c799527f9ef647c40f680cca4fb197c9a743c387860baa62acc530dd6315293cc1e5250d49de0da83e09e770aa45874ae785562b9a67fc27b1e7609f2665cccb095633fa936d297032949a610e9261803601ea92fc12f0299426e115909aa4ab08ac89a4da19b4209da8e6d34126b2078c55d5017822a27f257cc4ad15f13416350921499b712b466d4c69822a045c4bf416b825e05ac09843e1936e06ec4f441c59eca0f8410a86a5038926ce4d981b5202e31a227fc39509fd0f0e35383c282ef00940bb44b781de12da35bc6b71a09353607692549117222c6a64cc9999221168e6884491ff473447f48ab860622aa421c5b510852e8e0168ba29e33020c78c41638106058a847cca3211d1da6141876886330c641b84f479d063d1a068c0e301a112e615384b88347067c0d14011844e004292ac47f25a948a68c394d4869724f41a543e1927a0f82314c6c10c5126ce4d981bb13c93936a4c812e999347347264bbd874a0e8c5de8125199142be36586a524523cca83dd30f20f642ba2bac6cb07ce13642ba947686171bc41855245a3e22102914c3e90c89028605083b6a42f00b41f4921687870f0c799522586ae224267bc12519ed47c61de831f23512cfe1ab8b3ea32315fc8c84f7f8af23dfa8edc2cd06753ca63de9228908b211479481f923b54646195886a84e715fc2da88431ef64c748eb93bb190a09ca857c5c3244920661888818858b471c13682c490330c8c521480f8622206226fc12f09be203a836d4e106ed0c3e2b48bd286170c2c52d830f17594196a4186a89eff13842e18f7ea02315742b48cf89e4b1bc48c84e5985923c3a70fc66b1acd223e85790ab1e4a429c854888f202105c60b8803082ef00b400c9065170609140bb80d8975311242d14b97972e2ea260cce591832387c83646b58d6a47c291bc5691a1d48a683d8548a44f0cfc175431b86360c4450e4c2b98ba0d3c615522582de13840b99310a43b00b490bc4e328ed485635382d328ed484679982eaa41f0b44176520d8d2218328fbc3a718b91976166865ca3e31adc35c8bdca3db05848f14f0f82323c3a8edc1f1063d23fe2da8f4b1086140426f88fea3b3198c98251d7a8a249dc98e4d758b4a35d2670c3a119c1473e3778c72a38f013c0ca4d038d9e3dba2b7c5690ade340a48bc3770bd2245c2f74cf18af24c3c67884488c871bc432151c1a70e393a4aacf4312a946f62d286e0a36f1bec52c416f89c205ba672c9f7163e024c67251af818250427c7c6af0d513de60018f791f1d46ae9c388588b4317440d685a0a34709dc8c48278a3431b7c2f7475b8aba1d6a8cec493091d465e47b85eea3231bcc4f4518f8dd6359a223c6f1249d11162e2859b088a437c22390baa31b138c2ff4ec58ae63b1212ec1e304b9150e2a4854307d24d82612c0a90b6e0642606c6ed19512e762d788da97174e6ca2a486b913e21aca35447797162e745c5847718192e2e612834f17162eea8c4c04f040107660ec824ea2db4c04409465d847e19724a5c2c91295455e029831e82b706dc2ac815aa25f14f40a18e188fd71f7c3f59426915f1b7c13e44b5896a22bc844814320152d460f081e316a13d561be92ef06ed3d467aa844f089a3d427aad15708a63d5281fd03f204e08c472950d3835e152a499c6a30d4e24ca46bc1ab11ae437c23593b4a18b03cc05844e983c63df415491a0801f003c274486b801e21aa1a5c00f0695))) (q (q (ReplayFast.packedGroup 6 0x1144a958ff08163221c4aa887f26a2007c443895501620c9432982ed0d4e0b4c2b9920f0d621b2c2fc846d049e2b3c1bc8c93240a0cfc16285270c6e42bc1da8f2d17160f0c9038071056e531433a88d312ed19d671682231c5d0f0e70c853d026a04ec7bc43b58c42015436f8806858b1b2c420854a816325544438325003e194c36585f9076a0bb490a86370c7a221c00f82ed05a64d449078955064a1ac41bc9205067e53642e5836701860a7423680b1058a0f0c4e1912f15e50f0e5dd85711c3219d41e142c598460b121dac01f076a3b125ddcaf30ace2c0a5bad27d07660f147084a6b805a0f3a443c325159e221c2c78955109f0cc44274955864a1952443c32505da0b4c4438ad511af0de490280ce910f0bb43538acf064a14041988654858b393c4aa401f858a007c1d8d29727890b1600f83b1064a0b142db837d06ee52bc92c818e8b1b06cc46b42c5803e0ec4192858d06fa16c417782c52639163600f83b114d6161c2da832527763cbc5de888719550ec6535801f0d622dd42c6889f0b620df42c58f2f032a2ef462f83b126f92dd600f8a6b0b1616d45678655108a213c30f8f8494d729ac1928c9695ef418c82e8e5e950328e41e480292262210c8ab850094d7007c53594511ab529ae32a801f14d616c4a35849510fe051426580f5032216c40ba8ca094d7007c26385b70caa197c9dd4a398b6a16dc1e4401f885e007c1928a3903e2195251cc42f003e00bc00d8a38876b0c945ba401f885e007c1da8a80878f060c1138c18876b0c9432a83c70c3a0ed451c49c394d632fc57b8c8b1386331c66182ab012619ac7a64a81885e0c9400f8acf0caa2a049a786df109d2a062178acf064a007c32a81f915020c7c2c68502885f27c42174a6f9a223a52491ce831245200e4018a6f06e9206663f8bba8f3b1bc440c47518f3a1d426d0c6eb19f1362674c83fb1d2d35666ac8e9b0812446a6acc40b080a3a5a6abd123223a0fe48934d41803a0fc269fd06f26ba08641ba4d198c8618be3178ab09a23442c200910e99ef089474f4cdfa9c246aa655c32506f932761068c189927086491083789847308ca018e8d04564382611d1051846434254ace8d21f2100487b497395261bb455447538ea63a723d3ce6119261e9a3a9d11d080e449a05fc61d017d08b61168e9b07fe3a62116c40308164482114d49f0ea608a41168eaa8ea73a7411a91048e4f32ac74e42519d3a448c2009126803f1c9c94b801f193a27c407294b300fa0c941769351241e4d3c06180c101ee162c32a82510cc24c544b94727803e1d4c54a8727124d2a5600f89270ea61ac419291b503ea2a523a9c58b064a10be726814c817f50ec1e7401f803e4a5c05f86cf0ea6162c072807b00fa4d4490780190186030407b825102f6393c13a8f43085d203e37886e91812203c6a2446d842a198423686e0994317bc2f48aaf2a061254a87837888db524c028846d1dee546497f80c31b41007e65080bf0d9e162c3a986b1003e033a657c63b091d32ae88e83fd2245328630080be97a309949d840bf817e0bf417780bf05fa4ef45e880bf05fa162c64bce4d02b1324e31d930097a302fc17e89f117a1321e11a8233045a432a63fc6eb176d2fbe17e82ee97a302fca2382fd05d6070e0e1814c94db1bac37b8cac806b00dc01a8002927f29a43758a6c8f3b1e7449f4bbd80a60bba5dcc4950bd12dd62d686550c324eea567ce8306712abe07d9308950316b430d93ba86c30d842474a798dd633ba1e1cab1164e01c470c43b187620f0a51cce1126a20ce233ac6eb0ce927c607282ee93db0bb4353850293d3145c8b347f58dee2fc205fc0bf0a9a1d4c192877688af19ac63f866f0aa234e205fc9e9017e2e2c4f480bf0b161ac422b89ed003e3bac4f881250fe9007e09894e129e6034c06080d506f2007c2f647f58c7e1fd43358f73022a280a4f8c6eb181527b62c58cfb1a3e2a14314866b00e21fd409894e129e6539c93182668feb41a48f5931700f918a667d812517a913c64f8915a88af27a405f89ff1a86346c08a892d0fa61cd46038ab1024a01c40ae40bf88ae02fca3e8325295e02fc22b84f10c8e18a426a87f5173a1bac64691e719691fd619284108c531bac64c44f188ae02fc1928e4d08be1e7482a84f1024a51f2278c6eb1775115e19294af064a02fc22b8a390d8e191c36c8e4d09e21bac69a87f513c513c64f684d508222e74314812509e227aa51cc325155e194222bc3251c9a115c36386470db227b451c8b9d152928e61e4862928362ef475780710fdf28e40928a7888af19443f793d9295e115ca8349eb8dd62fe222bc12508ad1fbe22f89eb0fde41524fec7db0f911fd608a8a808c530f248258e5300e2076a22bcbcf171e2b3c31487f508ad02fe1928e4d017e27045db8c9f192a04540928f68817f27f405f89df022a2dd45408d3096eb0c94557d3d9152b52bc2084a81874a464c8f240bf93fa0c9472680bf133e04948288a810c8e25944f98071074a394c904904a9503280422f89f90cde415205fc325017d27f667c83251c9a2f4c0929051150601c472989eda4660bba4f5c45f18fe41524f4c9e9064a27ac3a78ca11386325c6558bb9036e24b408a923c93d70c944f6874f1f4227f419286f713d62a64498892d022a01c43e9873502b9) (ReplayFast.packedGroup 6 0x20166868d3313ea2fdc402892c8dc71bac371885c90c72e6c61e8c2f18662b846148a4d03c60e9c09789ad024a3cb4815474793422f5239ac5a50b3907267df8e37044e3eb2030c2ef0392057417682d305a204bc50c801f0c920874030824f0dd627f463f84391a01072617782ed13a628620aec2ef05da0b4c1638c4d140633bc5958ab5012607240ae812f175e07ae796903883930bbc5018cef1656024c55a8c4d05da0b1c427815d9a8e347c26a8c0b0d8a25345018c35061a218c08a892d0aaa1f243e9878b0faa1c0439a874703d60bec28f838902ba06240e4848b00d601bc0b1465d9696438a177c2ef087a19723adc6f11a3a233477e465d8f3a1d6a188c3230622291a21ec2ed2732007c35382d1248a356a177c2ed05a61a9c37a801f0c92274c1778d75087a1acc3748f6f0de247ec4938d45181235ec32e8c4a93a71a9416982d1003e274c31086df204533ee67d922517a91d6e37486b30eb63dbc3788efd119a493a50cc35f065a0afc50c4baf940633bc5958c351ae239ba50cca19175e0c2489a49ad973626b461e8c3315c230a4526812503c639be0498efe9c4301c47104d719ae2512c5954e5b8b724cf24fec7b508be18bc4fe8e5b291608fc8fe4e5ba202436c1138ea695df15746a24a1995de286272ac63127e107760ee86a88773197c1dc41dd83ba0c7a723c07523a209e2640d22d0bdd20e641c85ee90ab030442a4aef9f0632047c18aee8fd71fac9d94e1f9b061bd270ac29b206d15be378856e84e709cc00f4dc3903a4dbc7be4d3daa460bb2577c2ab15dd2ab669e8cfa80c301845564d838c92007a621c22905ce308a5f1c249273a483a030c061180526865f1892d134127f66218b9b135a30cc6178c49284227f44964d7f8de22a0a030c30d00c1356610e886920e9353e3e4878b05f51ad63788bd285df0bbc17e86b487730ee43104d3f91f6087c15083789a7b0e9c66c4d019a02312232ec5f709aa197256ec2af05562b7235ac2110d6a1b4440887cb1f423c946a78d829a6f1ac430d91bc9a531bc463f45759eca15d2688c6f91add24c64988d289a032c9c5578d7f047e40ea66dc4a919b52b561d3907e913b2b5444e4807900e33aa671ce5b1c8e000a670d3e527ad331ea628f911cde04d480740b5807202d260acee91f4d2eee2fa8ede97272eec5c98c1499870d441a98b98997f0e9c73f92ca99431ef49b281af06892fde61e8bf7112234ca64bcc9702aa04fc72a4c979ce6050c8094c938d420f9c90a4c8b8686546c1b24c7fa022521a61fc0d7043530d66a381251815303e0a38fea973f053c75641379c2a04dc0a4813d1ed504de7ca81372025234e6078b9f11a530c62c0889510dd303e8bb8ebb080645ea5cfc40907f63af25c6cb8d06ae0d4c6074b8d971a0d445cf4c19a0ee30648bc83ff22ed30661fd840522fd304e06b8fee977b138c9914bbb987231bc1a78bf09743030c062867c85870b0c61a4b91803a00bc047800e85870b0c1ab8b911825115e22b8dc30aa234dc3368d3c95bf2b7c1ff840b1da12b7e76c840323352b5656a8adf1a192e3e37591ce96eb30c4579cba106a20d4c5c74adf87420e946714ad587460e9466745ff8bfe3452567c6f90dde3312557cc07024a350a4e1cbb10dd62eb24bbd1851d8210048c0495587e2523ca6c45f98bf23b0246bc79711ae054c09e8e5491af404c0a08e7291a73b041fe9180910f183c9ba83a719cd158668e85611abd218e6a38d1f10a2280a42ecd1b180e3bbc4ff48478cd2387a420d3f70b39201e1d38d1a8bff1bb4680416d82da152a2c7c6ed17d9152e1ad88588a431a8435383e98a8a10842a5401f803e039403e93510186030407b884683e73e5c13a40b1a602151a00fc0b10b1e4f6400f8e830caa031c290401f803e19542c786b101621b240f9802f005a007427186510bfe177c1f482cf1a7e1b2465594470a420aec49290d283e70bbc0f992108ea712b45e2461f99c2342a2c7c0b106fa02c417582d30b1e0a5c16080c1025605322c7c0b106ed14862908caa8a5349d47724521a4e6511a244c6f112c911b66ac8752816311b4058838712a911b6058801f0a42255423685b1028a2abc2e190de88db02c44aa846d0a520c942c784888a53332430f93028913007c56780b112aa11b430e848888db007c05885210d6211b42d88c5f263a4df48e3885c88db007c1928acf016225544228ad50b1e11b436f818f0f7a033a236c46d0d4a0b9c310446d8d6211b417644958bde17a407d84950995148605886b112aa1484294861918bd14a629089550c3a14844aa80b1159e0c9400f8cc90b1e122617686a1242a122402893c48a432554058801f0d6221042d88c5f028a217417388070c2e514486f85210a521aa242ec2ed0d4241ea420c955159e0c9400f86b110820b9c236484192aa02c4422832515aa163c17682d311ad201e56f931c8ca716942f740b1959e0c9400f86b101620b9c40340b1959e0c944aa8b75064a007c0588955159e213c17686530b1e21043588619237921063528621042a1b7c5578c3e8ca70c9400f8f4b1ab50f1e1e388f28bf34614203917a816302c44aa81f103f2007c1738acf064a1ac432985f908a1201e4aa846d83f207c430a865308a325c48c68030876b218c7f983fd1fed0cfe42e8e3e858b)) (q (ReplayFast.packedGroup 6 0x2c5c2f7874f019e01d40368f43159a306258bc45f06be1d4423b948123152c4632f91a4960701d40ca43318662141a57dd35303ea1a9410a49bf819e313c7af89bf036a392257cc2af1e752bbe7ce8e7b026a4062480c3f307e2031472844f1920213c2570cae1094e12a458b4ae195f22bea24bc4970cf9109e2138ef095b309fc4eb866d090d284e50982a923e5284e50982ad153d28a65148ab082ff05fc83c817f1e363e1a56acfe91fca000c5718fe68bfb19842fe81ef0c412b162d488c88b1316b42c44aaf953e2ab63758aa2951b4e0499783f1072a166a53cca7919d51cbe3758b7a844b08943978cf6934327dc5468b7a9317262c4d04a998cda35aa546c1191a1d296e302864e949b47840c54a4582322a12514c3171709286655986ef14b527d64fa8a8293fb1bac37c8a5e93eb1bac543494b92962a5a466c94d1199278615782a915891d064f08741142d27860f181e71459275673388f4862b0c5418e831716890c56514831514a905063778a54827b04f473581412015274e4b289c98dd6259a4d6c0031dd2096c7e449a19f5208d4716498b845e08cc71942258e5e3a3a0a9c225131504f609e81531c95262e6438e851d010896117822504663a4a4a6c6f712971bac54d493d989a1bac62449338dd63452498cb73076b045c683433f876a0cfa446c88d0c0604b2420c6ed12bd15869c38561108124be2b38848904320844044923a5920f34281455f895a157a420c5a709b62102485c605239923ae5918b8091bf275c375827e919b2184559488b81f211e234dc69b1e411e4e02683ce814f029c1e746b58f261ad2442c2ef0de9122609d8dc085df1e74187880f0912180413982ee8adf16c4358856e89131b3c4078489173a356a244c30f101e007c300827311e21acc3678489124d1916210864490c7484c1bb485d8f7a1512379d3311eb902a6054931c8dc700bc79846b5a856306a2b7d25d03291346268818e861f1ba418886f50d9e356c42e856f173a0c3a2b7c601061e007c42e94670ad21b8c2444569897e16bc2bf85ee89131b3c7b791fb0c8615a48d3430f8dd2519c18784890de65454a618a9a8913237c187c85d061e1abc244866326d9122648c94670dd21bc4604942316510c3ea33891909120c3ca6188631afd0c3e35a856f0de20c3a244c91928ce2214a618488910b1bc44cf48638ad215ba430c6ed152d217630086f50dd20c44177880f10ab007c40ac57f26b5203e37489190de21b3c3218c092986249a404c3a709e9201636793990f3a0a923e5c6e90de22bba3a3c11711d51c162d694b48d6f1aac5de468f860249e20ccc22b03311a3628486b68633138467840ed81da20220ccc47f10c1059e0cc8166854b180418c82a500c21a3416d8704854b1ba415286f115650a963a3868d0d9e3bf47b789270d1e0a9218cc68d0dd21d1c32186cf0de2249c50085f502260c62382c6cf0e091a3634686008eb74cc49da468d9232007c346874705df1b3c378947505dd1a3e34782ee8e8f0184223474183ca2b12382d1910ca91b8e37894748d730e9c1d18c988d1b15fc066468b83ca252a2b2c5651edd0be665182f88c53031498b89328133038c04c45e5977217ba2c4c57f232d15d602a80308ac306c42f243b98d9e1bc448a8f6f04fe0ee20aec6eb146101860308f3302b90c6e378856080c30c6c37a80610d9e0c8e195841086374fac0aec15d00c20c6c191815c8ae3083468a456f82320ee63468e570da105760ae80610de215bc5e98b39133e0464a3a830f0da220443c087cb077115be0ae8d0300c21bc496186f10ade1ae4a6e8789102a22122b7c6e9140115762d290d4875f03dc13e415d8c0201842d6815d0afe242c367832b09be203a0aec5ad028a057403094aa82bb1bc403086cf0aba431494c94750c860cac0ae8789102a1b4444b83ae82bb05742b781e1266e0b94089899e8adf262c5ac8b53012638822aec0610dea1b3c22cc32b06f910f68748eb5046244ea1dfc66104f90ee645282df1c2e2f4a1d7c5710aba327a0e3c2c308ee0f645cb41c58382071a0aecac512ea24bc56b406180c20714030893d02b90cee00f86f485f3423c1bc4067a8d610cc86f4061a6a2387c0308cc90d9e08441dc806705da1a842b7907b1a51084635282ec80cf019c03086210dbe0bb416386f50d9e4f6c20882fd0da2063c40881610f261bc437491fb124e0cec625418981a62152033c06702bb1bd400f83bf075e3842030d35100ce1b3c030887f1ab5019e49186f480c31ba4188806102ba1bc4374821119da062437482f913462f5c03385690d16233217cc6b905df1ba47b785690eb50626374888b17f233944fb8d0f0d7248dc3688811022a1d040c4816121b10846030815d2732007c2ba864e82bb4e6437886e9181201840ae86431b06007c907821d0de21ba47b78d5b1af628042bc8569022a08347e3415d983e007a030c2ed0d4e0b1c16882d305de0574030843d17de1bb443186e3025e1baca2488050c52084417c8ad9148a2f1c3a381e3074e5062108c589042224c454c943916310be617c89e119b22c445468aad03c6024c08a941909ea1a4422c8d7485f30be43e4892d15aa272217cc78b155e0be2314c9d5199e2c0c542862919f6078c049878d20523bfc3b692210e0a098c810822b1c95) (q (ReplayFast.packedGroup 6 0x15ac3b487bd071e4b947898d051926107c2f690b91331055e0a4853506560cb421c801e82931dd40ab814908463faa184c30b0611108e34d8423241210d403a81371fca000c7f48fe70f7a0e3c789850910be4c9c64d469b80fa01ec34d81368eeb01d47a78845086a48248a69149026e10e403e807b01ca030407b80192962210a29ac5350eea20ac422d14f02963f5a415c5351055210e09693c70a122b8c8a547758a6a1dd4415c80b026d1dd60ab81491fd51da688b814b1f7d18ee0e08769044653f229ac6d70a6906ee3ba81bb0b13242c9ac8b4703c22ba229ac53500ea15ae30287bd031914d603a882b0a6a474402580e5237e1614a2080bd0186030407c85890bda0de419382e70c0a53cc09585090d92193429d80cf0566094c56a814b1e1914d636b882b0c76181491685ed084a1b543558075071e4b9490e85350056006408491bf24520bb406180f703e615aa415c07507c220ac36b86050f7a4b94789922d2172236a415c01913a115ae03a86050f7a3c4c32684c90ad643ba405c38f0afa01f403d869b8182006409543e192de0f82332c14b02aa38da31dc07d00f6030400c812b0c0b1814099813f1fd518167b5814b20ad0f861f081b724ee31b20a9c15310e514ce57f934316b9123e1f7863b102614cc2474471a38a3984a3484708bf31ab458845b5a842531c452410788fa511428c4029805253c4898810683ff013c92e81fe8ad7052c7d6447d88fa1134405438f825e04c400c9290819f1ac41c78d3c8047033c7af855f14e6008a2afcf5f2a2e38aa26ec4dd055e0aac57244dd96020aa463041d983b2410c8228f050652410223bd0fb228a088c89441d9827e07621b0c5550ab229ea10cc6eb151d07668508f23213a0ca484f40cd8ad6308a007c01f065a003c323801f065a03340ec85b50d621b5c3708843287a36dc26e8053079a11bc0ca41d9803e0cb400786c70d62076417392d1003e0cb436b800f03b20b9c06693eb04310b4665886eb1969086636380e5003e08643a782d113fa53cc0b9812e85a3007c1af86b105a2305c5ba884d12ed0b462fc919d11a508662d8816b0b62007c1af80e50d6208641b0919d1089086607289fc83b3033417682d3025e1a9c1a59351003e0cb400786c70d621b5c10c8a3915021b8434d94d308de076430289fc8433007c19686d7001e033417682d3025e0b441a59351127218f423b874f043219941af855e8ccb131ca2693de8abf11b457b85f905e62e4c60b82c316ea135445c83a50abe300223bc01f019a0cb436b948d0b6224e4a2785b10cca51442498c8509950866532847710560d7c8778ec10432089c88b4939803e0cb436b80cd05da0b4c097834b26a227f41af884591a6305c5ba8845074a42f2066c01f065a1b5c9ad80cc851704bca068019005a248a066c01f05160cb40078647019a0b9c07286b1127226fc0978131281a0cc44c991cb049925be37594e492731d3c00f893919be26fa145c01f065a003c32380cd0d6225bc4378f5909ba16b402986e1079a119414549ed92ea283c52982ad151525d657c8ae718c925be06680e514c61ef4a79940d0e6903369a8801f065a003c36386b105da1a9c16980cd151a01d403e94b30186030407b89ed03e605ec3a78be31c9e3d0c4ba86f712dd2a3600f82ed05a604bc9ad89be819b0334535c5a51901033617680cd05a604bc531c01f137d28ce03e807b01864f3a302c35f108a2c6430249fd86be11dc3024977946621d652f86f9156520bea7985e886c30d84126482d8536322c1508686905711dc1af913f21de08c476043af857e4bdc07d83ae86bb035c937434f803e03265678c54801f003c43a800f018e3a0c00f80c906ba0094097801700f60224045832d0dae033c64b8f5f11e620ac416834f105d24e623b835f11ff42dc6078ec0908b0d7c64b855b05851ae69c08e610bd9181664b8c108a0732d435c8c8c88af322c14b8686801f003c32843af81ae090a1c1c29b11f609d21a5c5ab16050cc600c8a6a842328f40928a88838b01d41d7807c801f007c19686d7038a003c47f94b3003e0cb43958387291a47543a7812f019d071600f832d0dae003ca3494b3003e07149a981f50cc20d2c90782cf19fe119c1988210838b003c30e800f003e52cca34832d26b64d4415f82110662119c22f86050daa0e0c22b844b108a308c28190fd2256451c0e28f5a908b007c35894ed137d140e4fe927a88af0afc1e5821d049e308c7a192028707007ca40433186be0cc44bb8991172e2dd4161811512710cc622f8adf08ae3142108c35f08be1d441c1400f803e0cb436b800f003e0cb41088331070e131c30d948c86630b9c072845f003e0cb435883310ea2039400f945306be0e0e23b918b1fda053c7614211803e2bec15f800f108a4d4410882ed06be188416986df025e2c0c53183831cc2234c5cb8b7505860f642b390611d990e0e58182bf151a0934531400f803e0cb436b800e8663093436a8382801f0cc400f82e703e207e419686b10daa1854007431f863e140a198cafb003e4d44198835f057e2c5c9168e6114c6234c4c88b9716ea0b0c1ec81150ace3fe2531c45f06be1d4423b918b22823fb4878917d1d8613bc1188a6296333d0c5664b17803e2bec15f935106be0bb490786a505a6093c310812f0dbe) (ReplayFast.packedGroup 6 0x160268a39221e036c6f084b10896113c002910c801b44540d3808100be28e4887804d050e1a14076909080170004885805f2226013451c910f01e6440c848800b221a021c0069115050e1a14076400da21a0e1484880f3220603c474a805f1472443c889804d0cce003402d9108801b120401d847d089a231c3e187c1002608c43cf87b305020eb43f5800c80b74434848819f01e6440c0788e951472443c04c90ff0502016c406409980a2443407980f11d2a28e48878099016a09ac38140b59d2a054c05a90cc813328e4887870b0f42016c935400b81e6440c51c910f0902013406d800b0e161c4c3d087c7013212c425b837f0896127488a400ba122067c079910300be28e48878481009a036c6f0800b096212dc2259115000a43fc04281810f4a0262002c39b093a001431a8b90830303141c080a3a75e442204cc04d1472443c0799103096e44540788e950ffe016e3118ba080174244078805f1472443c240804d01b61f0c3df87a500b6068c4d7800b0e5a41f41ed8509270d016e079910301e23a5451c910f018a0a1c140911521fe016c224802f06fe398c3ff86230881016e0799103050243fc143911501e23a5451c80a3221d000651c910f2226000404c910d0726060479c80f101e63a5488182870502016c88a90ff0f86127438780a38146118414f910902a604420c0c1810e3a1f1c02d81a7a20603dc4e84181a226000404c910d0726047c74a80f7220642441439115141e127208fc80f212102f60c0907c813328e48878481017a1f043d987170132440c0798f392122113c17a40999472443c14391150a32026205ec04d1472443c06d84b1089e113479c910901e6440c14380bc8003444c0008f3901e203cc881805b1d2a01648488a39221e120406d87bf135e0554396907d0ff2444202dc04d1472443c25b91150c6e2e82000ca39221e444c240804d01b603140408001205e016c0d387b10e521efc3cc84b108a644242de85090a22105488840018002424205ec07f2229026603f91088003020451c910f2226120402680c3017a142408f81a300b2000474a80f722060dec886809904a6096c12b90cd266a43fa1bdc0591d2a10948e2411f809a28e488780db018a1efc2588453089e44248868415238a444420c8a36817b444c0cf80811472443c24080db285a013451c80591d2a109446588cf0a5e17b2026ca39221e03146f083f7023e4444205840507fe3a54884910b01ee03c41c5807f22063ce484883ed222a17742848287017a444c026819f102619fc29b805b205d02f651c910f023e44441ff910b080a44241fb9091261a04fc817404d9472443c08f9111080a44242058e95009a0ffc885838b017a32cc84885dd01ee17b4241837b1726441a33fca39221e120404080db2859047e52683f71472443c062811f00fe042c31b852f0a4e27a49b0902f222603dc0788f51117e016c8818f392122284c38a81a3050219fc87f411f949a0fdc06291150ed6444c5279109082a14bc817805b034e047c39644838182030c05e8cb306cd047e51c910f0906036c07b80f122063ce4848828701021d5408f4a4f8ed6444c51c910f0906036c2038e9501ee03c48818f3921221a142298a130bb651623b5ca39221e120c52683f701b60314060876b26d2149c884910d07da101c043844d005a3a5407b80f1278e42448818f39205e284c143805b03361d52526c3f71472443c537910b07f252cc884411f809a284c227910d071a047c7de4a13841e48cc866411f9426047c30e90cc947303e44e84a3782aa3a52510c41d1025284e1e68a0f88960bd617a8fbc93fb055488849e99d2a443c537840725e644224e8d0911d2a203e0a38fbc860b203c18248dd8556078c186820d11ba3df24e2c64b003d270636b874f18450f2e2fe864d079526fe4ae8113144926f608988ab036e29323cac32b1ba11836306878f8fa24a0a101c2cd04060d5c3ca878f11751bf63f482c906021bf24d6cd790dd635f24bfc01f064a24424b7ca310606291a49cd17513d24152485c6ad0d51236e5d0807c91a745448a5850f229d115e16784569173449c8a1822b1da921ce439897f022a2d3a439cc69022626f2426c61d079109464d68c14845b08b412848458d5a193a421cab710862714a368ac690872a844e28b1c905720ac00f8843165e2882421c317060628da415cacf0922293a38cccc50e32401a3bac5ad23dd1c665678c53003e2d4c34d8cb1176e32f4a618a688abb15ec2ae46bf892a0de234dc6bf0d362d4a35fccc50e321afc606471986062eda35fc719192a1afc47e947f198a2edc164812527ce1e3445d93ff069a0ddc629471998621afe34d8b53176e1afca3f87190f0a1fc43238cb9176e29a466284c119791c66455941513824a7c64a46bf8c8e32e46628bb70d7e1a6c5a982fd024a1c6457a8a690ed30b241068ac3266d1c663308cc50d561bb48de8ca88d37007ca2e460585560834a7c9336866f0d5c19b4165855605922b5c6930c1105960f081648847284c2114535952a43d420583ff1d11108e6398a5705562ba20f7c1f703de00c220fd1230a2240ca196c32d003e0caa185c45302af0fe438c879f0f4a0e0405d83ad0c46296a0a4c1490a6a0cb41bc81490a6a0cac196801f00ea03dc8e88871237e0bb400c81570c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac6b0811705e9262e36c869f10de25f4376943285eb1b6435082eb05ea25f636c86a105d62cec34f8c0912fa268c08c8bd710de1fd24bec6d90d420bac59d869f287a045c5eb496590d62dca4b1ca6707d90d461a88b988ceb0784584406580ca19d4118822b1f490c76186831d175924ee5fa8f7d17f924be1068bbe9243282c1568a50922f07648518f11208d233e03a802291974224735814f1f15231e5cc8c41193a26aa462cd4913ca32745f34029914200a49a548c1aa6e4d2a45fc2e10d2a32fa45acf4901de038471141fb84e23d52013c2c92385005e013801703f51a3e2f9868f03ca22d2445ce391fe6102c7fa478f82320a360f282e5051a1e3c3c348618ace341a42fc9bf022a045c4ab48498c0a29da312c5b102891816375836a8a3f258c5208e5914fd0dae559836b10c1138e1808604870721a41c144458b4a111205fc91706f902c627180b08083014c05f40138082004a1b5ca1915660dac3748ab086d70dac28f886b10920c94312451f8b021614541801f145a147c1818a4290930daca35945129e621221b5c36b101d147e4078a4305920b6c9328a8b0c4a0dae52189650aba217c516851f003e0c941b58a8290bf2a2c45587870fa224b49b18a828c4b16c498e818f00ea1ef40a692430045147e4bf801f064a27145458e4d154e35642aa81250d8a2acc42f84d50f9e1f243f287d50a3a147c2dc85bb152e161449d90370c9a29d431292cb153d217e559897f151615544e28aa7003e24b44b2885f212629d444c93eb1556285c06d8a4a90bf193454f4849a45a008a407c64315611afe2d8857b0d7d1f760b787dd0b9a4302406d29906f105c67a08171271d1fe64d88e6d1d3a052c717437591f626c41ba47c1845600023d9cf9915651ec615582ad14bd1e7e93d82351e0d1e661ae92dc8ed74a5c03e94b311151d56770923a8ea70aac0f08ee1274d1d1e3268ca48e7b079430788b105c1068e10681a28e5b3f7436b8ffc8e1f4a641be47038dae3aa234bcd07074a24ba16ec1e5055e08ec16e87608cff30e43758c368ccf0e8c0f28f750d1d18d63a38d068bb3230434745bd8592389c452457181ba4e3464743ab87560c3c4e6452d8baa25f2293c57f0b06356a291c5af2371137e40e936f114d1276a708378891f239c42483a128fd120e89e90ed04623ae2240d2551d5911f6027935088d71ab439e444f844e2312224c74b143a28140f38a3e88832b245518b1f03c22dea21fd1b715250c4635e84d50d2d028e0518311061a2ad220cc6eb17a50c461888c0a87b72cec18b896e875b2f242558c088737129c3a9438d97620c74523437f8756000a1bdc57f24fd0db626f8f0886d73c5c8d4433797fa1bac5ff4309822a044c59843078dd62db204bc0f5012d0a7e0d985d881471bac051426b967208345164245848a0d641a342578226045c4cd8db7179908ce37c8c08845f30245ff8669180902de05b845683a70bf418481d328de26c491082a106ca192c00d807904ad074e17e830904661c8c17e8309045e362c0e986d90d8e49248c58235813649ea0e9c22f12ee074c17e8309184e0872119c30905fa09aa117c30905fa0a7c1178235046609ac870429f984e23ea117c2fd053e309c17e89b1045e0db44e142f58dd62ce2117c2f5045e26c489f821d03aa53bc17e830706020ba40e98b3d1b150bd6a77829b21c2492487e82f5043a26c400d90ef258e0dac87c86851b1a2eb46418b4906ae1a1c60e42f585fa309a14fc2fd1d5608bc746826b984e21a212bc1af02b1090e75c822b2279083e4908eb8838b03940e241a79ab200020d1c30d0001036e2fb866f01b5060620b946882cf0ab41558a1e823f289c0f18ac08207054c32589c081db409c743813b2105038e5f58b1511ba354206dc23f059a0cda05ec98b1f563f3c1188e34816b07d415f40a3980e0c34558409b8cda19ac5524099950e15c45eb409788d6090c9af401388fe114c1fc801280b7124c510404d8c964bd2000c0012121011603887188027038ca8e80968003203c74a8fbd0296444421c800100f90036926930a8003424400080c1000a40bc0998fbc800b04240954001a122000474a800513f900060788f39212200040c28fbc800303c479c8a39221e004c8848453001a442c0029111212203dc8818001009a217c38e87c7199a445409f8425021614ec8174013801a442c00080c51bc20e2c20c848e801b03c479c80052222000451c910f001a4424009844b089e538c88640139472443c84880f11e72001488880131a99003684880f11e7228e488784531a9a1f0c3cf80451f79001600080052216003479c8099221228e48878453009a026c83e8599221a329c284805a813728e488784532122059c0818fbc813348244e8405ba12228e4887847f009a036c8d785d30962004e3e0871705e9003607889d0800b00040628de10a4e1084657938080030014000400b884214b4291916c800b28e488791130bb64242000d1130002442c0058f392122020402f8a39221e120402680db018a00140d187bf0962112c227845301464432002c00d1472443c240811f1d2a03dc88182850502441c87f80050f821ecc38b8013221a0e14227843e802728e488780db0186004c10790cd039a4cd47318253068202f404d40138896114c24e838d2211) (ReplayFast.packedGroup 6 0x1236181864d017a048419281fd05fa0bdc1788143091a477a1eac2c90d861e2c3ed92a905f618b4269811d07a912362f981e50c121a2c3f4878924764fac5654143817a1b5417e86ab03c2050c24682e5022e0bd4683448d8f0a1f947be84e313d5050e0f0862302862f4c45e893a8287078431186c3041a4cdc3b487850ec6529411c82a700d2050c38d8c2285ef095c17b8be10bb234c217bc4e30dd62f9212bcad10d162c220d2c27d0eb609d2090c1a50c4602f417b80750706094c18182fd06d219341789537086e10943fd94510242095c345897c84af54dc03a8257179a332c1068fc5224e052c84a4257891a08345e08be704ae158c255872c891b045c20ccfc500063f0c5718fc08243094c0908d0b17ea352c1068563223a449c79e8ae322450bde18180bd05fa1aac1b4864d034a0bc420c84c11e420486090823783ca2f4c36182c9041a1dda090c1e50be604845e2811726ea22c445f412184a6083416486c303ca17cc08b8f2b10ae0f043b0878d0fda1e1402c806f046e0bec17b881d0c5a1f941428121091a4b2c47292228983188c05e82fd1a162fd408b820d098226c43fc869b0ce305547c644c1822e35bc4948d6909821fb43c087dd248230ea20cc0bd034a0bc4326830305fa106434586eb017a0bf468781170b6a35aa19cd187067118ae3558f20883325f42e1946a834b0da405e82fd0606094c32688a70dd61aec5f08909120a34c420c82c9041a17cc0f284d313163cac1e087610f1a1fb4037823705ee0bec3158285034a19c4911498b822e50f467c47778eee4dd2453c8a717c925f637b9434914f0c0c05e82fd0d1634d23bbc7df0fd21e2c3b2878905f608e409a89be8d3f00ac00c860314c11a6e05e832506e6308c30cc86d240a008a305c27d009628d22b0c41728ed0c0e05e832516e60bd62d89451031e48b43de802284d709ac1068302857b02f41928306817b1ddc17a80bd057a0c0e3758b3a857b25f405e8c27057a0c063028a3085eb1ddc05e897d184e2ce41b582bd86ea068a05ec2bd05ea0dac05e83171fbd02f615e836b060625f417a86d90d3e309c7c0856126d602f41808be10aaa2f4a05ec21d10d2087c47d801b018646fc05e456186d626ac5f0855917d9155e7d78fb5080a3eca180c20d06020002181c557057a25f417a8c271f0215845fa8be10c9a1a6ca3483028ac30af44be8c2713560daa2abc2bd073a25f417a836b0c1613c60f287e90f120c5c17242bd8dd60af2181c3d90ab63fe215ec97d0c32193461382f50aae26ac5518f81151e0af41ce86ab0fea0c0c092905f10d6286c54d8f210ab213c42b090508feb259c55188ab1162229a30cc557057a25f417a8c271f0251a430c87f5131634ac1ec83030ab6458a4c5cf8105ea155c15e86190fea12b4181856d22d6131c232846325651fd6a3f8cad0ab21fd2232c465098d26068cc919f0c4e449a30cc6190aae0bd43fac3031fbd186615e86ab236a3e0430c8c510b5a4aca2abcf8117ca155c32688190ab625f47c08be50c9a20641ec82db184e26022abcbf912fa0b6c17a8a4703ca0f6c39842bd92fa1b6434f8f81057a1bac5f2855717f217cc52386090fce1f443fa936b11ea2f5a2abc2bd1f021bac5f282db12fa1b6434f8c270c9a20641ec855713030f6c4c045578aae15445f8936b17ad26068b193a1045e45ca2a7c4490e6113c65478a770a9e2a1a15ec97d05ea1b646138f8109e21934181898b119a1a7c9b582c90dd62a3c5438aa309aa17cc65f87b914ee0af450d44f1860613c2393c7271b1210242019118929f0fc41f9802f187d13c63558c2712fa26ac8da897d05ea1b6434e8c271f0213c41be91b301ee085496f879f1fc513c649f84f11cc24e844a7879f22ba10148b7497d9302309c4be898e93a3131c23188c8844b089400090eb044e3ada4dfc30110ad260636c869f10de309c4df8d13137e26046138f811a7250bc5fe49c19a762ffc68a8cbb155213542a88301250126fe4c08c271f021bac69d8bff285e34524c0c7771301018e15580629303309c4cc49659a761bac69c45ff874e506440442f585ea1b6435082eb184e260424385ff0db21a841758964935f27ec08c8d148bff260417a86d90d420bac613848710d6045c2ff499996fe1bac5be49818db21a7c17a8c2710de26044c7cd550dee35ea4c0c6d90d3e0bd4613886f12fb1bac3768d529083368467e4307860e2dba17ac97d0db21a84175884102fa260417a89be9303263c17ac981061a0bd24c7c6d90d3e21bc466498185ea1b6434f8c27130221bc1ba8001041a23324c5c20d13152606420817d12fa0bd436c86a105d6309c1ba8001041a26fa420cc2706ea263c4d7897d05ea1b6434f8c2710820004106895d10de1bb44cc484192fa0bd436c86a105d61a7c4c0886f1082068c17a498193020c044ae49af92fa1b6434f886b287a341a4c7c97d05ea1b6435082eb0d3e263ca1e8a87135e2d9a4c7c2f50db21a841758c27131e26ac4b349af984e26ae106830113170dd4000497d85ea1b644be898b022e26ac2aa812503460c34a759050935721ac36c86a105d604544ab498b822e25f443586d90d420bac7c08115130525f636c86a105d6045c5b9441995164fe469842f592fa26ac17a841902323bca20cc98b083225f24d5c98b12fa)) (q (ReplayFast.packedGroup 6 0x2f4364860903ee0ce41b986710cc20ae413d83630ceb1384a3b43638056535c08487bd06c519c6364860903ee0ce4355926707621394a6b829d0a821ef43098611078e1b842c8855d2656085c12682c513750ce605e837306721b2490e86ab0ca2185414e81ef24ce0ec214ec4e520c907de364860900ca07dc2a485410d4e19c20fbc0bd064a2a7432881f7265a4b9401141f78d92185430e80bd243a0c94355808d0bfa07dc13c837914c20a740d983668ce31aac36480bd064a18ac272862da40a0de2315d477259a21b2306c61d25a1182694c94b3252e01f403d80e50202030400c812b0be3245c11185e59f163ed4281c13f1ec1123e24780270a06008a2ecc0c1018a4a6c095455f8032007429bd40f0255140e3de93610a6e14ec2d144e389c652cc24644e389c6123494c929701ca04047dd80030832096c7d244e3891a123e03e807b018a5492246ce2f079719c47e341439f1e184c4914027a8fe050c04b80bd064a01c401383c1041a0f2ca59807d12020e3c08080c3043e355c0a5813920190f2e1e5821d00561146097802287973a740a58e6c87832ccc0898996804f51fc0a180bd004e0f0403886ab1c8215b436a8bd9041a38bca768022878351fc94c94b3252e01f40728901071e0404061821f122e0bc4106822317b215b47da42f19f8a3f1c2028fc0804f29ac0a180bd064a009c599820d28fe01c43fc8e2f1c6e08843fe8b6f06862cfa013d47f00e2050c04b80bd05fa009c4cb820d05920f040f281e113b625b433081c5047339042b388011395009e535947f00e2050c05e82fd047239042b38bcb0d8608343fc80271c5e08843fe8c5106860d5c6164239a8fe01c40a180bd05fa0bc41e5823915a10f2e2d680bd05fa2f7c22882e50f0a1f949d983ca88a316b40f283cb828a2f6a178c0bd0b5a51fc038814305fa083416488ab07821e140f287f105e2051469794211a610bc6164947f00e208341e081e1161e16d45864143a8fe025c05e832505fa27745b58bdd1156044c03887870e12050c1818d230b5a057c1784303836e3b6a178d47f017a0c945b5809713ba2f7417e80710286044c2808e41281a157a0afd4b30a0d050e5b589dd11561e1c3e88709022651fc67a85671c82057c2478101036e334c2d485ef1a45038e0f283a705c21e143c387e50c19025e05e81430606038c04b82f106e60f2c3798c2487971aac36485b709a20f2c956845128ee165c2a44451817a0c94323864b0b6e49b41b984d103fa18f406643cb8b6e13949e591cb29ad0bc604b862b017a0ce432585b724da1aac1bc926705e20ec6095802285e300ac00c84e5279611448e5818f0f7a4fc204bc0970c960ec401140978d561ef404b83cb05e20de21e5c12124090bc605e87bd012e191c325929f05fa1aac153837325321afc090812b25ca498c1e582f1255e06321e5c1e512250bc617888610796052c0aa8ee287970f24842908d210e422c372850285e30f24746912d21e601c428140978d92191c325929f079202f419282fd0d4617c435286310c663994a3b8097031a21b42638075049a0b440f2860911961fa43b2878924760bc4153837304760d140a381550cfe308439642f19846052c0324121821225c2071c12102860c0c05e82fd01c60bc494f83cb0e322ff46898ce70ace505a1e5c12102860bc494f80e30606157437b80bd0ca20bf466e8747098e341c254811710c21cb2178c0e30606193417883cb091a463a260c6f70795123605e82f105fa07942468bcf1786045c1d384ab8bfe1a5439e448d85e224cc05e82fd022e0b2439e83a70dd633a21e5cbfd1aca344c0f281170dfa221a071c303079619340718bfd1aca530c6b943cb870e1942071c6ab0c9a510407186f71a91038e79086f717d2530c071414382860484325896487470b243a94143a8fe02f419281430b6e49b41d183cb0cc6197c0fe8071091a15b4746811f892a047c5b4449583ca19d2246cb7317b23494a618d208747050c78e814328c251420a1c1430b6251aca2885e5092a063c265837901860a7a0a1c121017a0c940a18647098e51fc05e832505fa0f2c36f926d07450f2e35593e2874705ac0b7c07102de349c5b98d2119a20e8c2548ed51cba04e45ec82c90e7905be2b68ed5095a129c66b4143898e51fc17e8b6b1a722f7466986511a4601c416484a90ada1d4c76a8b0b0cc20712090c623024205bca3f865100e2050c090816f28fe188c355937b0cc24c0c0e28c5f0e9e0f2c263821d1daa3a74106839b17b1050e0b781210c461234a068651070e050c2d88c812566125469f861b0199050e09080bd0c4619441c3816f28fe0c0c03882fd098e12ac5688b0715c208342b6814289570784255820d27ea4cda255cbe10dee2f62246c12102de51fc05e830300e20bf4a1e848d0472262c08b84e317951236a1e947f0c461aac5688afd041a159c08b8fc70daa534211cc1e105ca1e143b18239047608341558be082df0484311865109c20e1c05e86230d92194419286ab02de4f8c308890b174651dc095936112aa51c416c409d829e386204bc5c90b625144959931d0996027404b43d59846019415bc14b056d050e8938ed513622032090c303017a0c9417e81210daa19340fe82f705e2050c2468ad716022c6c10681170be61d0442b83d50efd) (ReplayFast.packedGroup 6 0x3dda0c1c18324820b2c3c38745032e0cdc1ab8d1513f6359c839818b03ca05543aa4197a4821e1c3a282cb041a065ca0289ea832f2f4c5fa899f2672079419a8fa68307060c62286eb1881016605e83250c9a1aac36494ed0f7a0bf402c88c7091a01bc0c186eb1889060e1068737172901be5968b4080b302f4192864d00d60dcc35586c929da1ef402c848d04d6261c5bf8749166d016605e83250c9a01ac1b986ab0d9253b43de82fd248201bc02c41639f6a05547c5406f83ca49043c282cb1e4e1f9485f833700de35ec3a489f880df1bac6bb406b86f203f490240598f7a016471788f313de08344cd40598f7a1e1c3e887850e0e000c04083f700de0f2c113822b00b2129420e842900d608344cd8bf51c3a189c344406b8f7a27bc6b28bf31c3a060c6718689041221b47818197025501661e5806f00d6016410a843b073a082c4f78d0917e6536c70e817f09ea08241028162841701bc035805904160834103899b179a536c70e817f09ea058e0aa847f09ae058c7bb4215882e14ec2f688c511b223540aa8d0921022f320c4c189004507de71882271f4d062605e8325012e009c00a864d0d920bf403a9537086e1094001814303b204360fe810d03110766001825307061064127827b041a25ec39b899a81ff27ac5fa40fd805621b410e8064811b025c013801501fa03fc04683e507c6105c212864d0d921aac0fb918706f21a7c80e81d9049107de05e8043064a0dcc30c8064811b02f4021864d0d920c94355921d028608b41b9808d03ee019434f80752a6e10dc9029477042a16542a4422d8d921aac8c3822c84f701a44e789ef133a261c0f28f2b05921d84071823b138e0a9c331860b1191093e70e8ce315c605fa07fc0bd00860c9432686c903fa03fc1b9806500ea54dc21b84250006093c0a1810c849f07f40c4c4c9031108560018473058a271c086ce1d1c9e338c194817e81fb010c04b8027002a193436486ab021a03f48c38215045a109420b83e307ca019434f901d049309241a383430f7a06b42904249848e06842ba422da43a1a7c33a42158c9a1b2405e832510da19d436483e506f207668c3901d17a2546c1a386a70f7a06b41f440fd812e00543268027017a0c9408680430d921aac1b9808d03b207dc212841d07ca328c07e804f040213840e841f790da19d20ecc25300ca01d4a9b8437084a117c90e84191f721a7c111920503b23f52086c0bd00861934364832503fa03fc1b9806500ea54dc21b8425021a050e3de8142821b000c0fe810d03133ed47d981299f5e0ca47d8410d89921d2c1068b3481ff02f4326832503fa010c36486ab230e03fc08683450f7a06240948065084a050e49b8548825349d4149938b0045043635386a505ae0b54a3b8425082e0f8c0328a610342015207fc6c9068e0d0c3de810d0d4e51dc2128022808708843fe8738804f025c013934b049202f2013c0150c9a025c05e8325073a009c243809d139a2b6426f4027817a1b2400a8417085210c419280970c9a009c1fb86ab09b24b5c8f783bd1d4a51dc2a3859101fe1ef4a6881290286053c0219519056d010e02183c71e3207dc127805f29920e1411687a3042a3a6a127c14b1ced08b602f94c9070a212c3d18e1b042b070437f41f7829639e20a1c0431846546440b8143044e38947668ed310963b520a1d127224644944258f3c825304a47468147211104a60a588ca804f077c436802709b215849a54027890e027413f89cd041a116c4eb4015812e02f419286ab004e04a40fb801501ca050c9a5848710e60274106846d0e4e124c97e9201131209fc05c8669174244ac7508409223d050e30e8650813b0c244ca811712f5005605e8325002a027407988df23de3bdc9a5409d83ee005403a82b71845005604e92990046085405e809d06e61b243de8015068e0d14353810928ee17649cf4015817a027410a86c9064a138c32880bd25321b2419286ab24ce49d4095802d09ca050c1f788730d52184430986e1049a03ec00a4215817a02741b986c90ca2198413d824f042a524c05e865105764a641b981f7064a1aac01585fd25ca04ac22f80d501724bcc752887313ae2b64116853515be089c13342158f7a091c1a286a70d4a0424a3b82150abe2922127c0bd0d920d8c124c32511bd027604e83bf0ca102760fb809d049e033403e807b0186006c124824f013a07dc1bc8341067a033403d801b271d093e31681f7013a093c3de802b02124e3a127c5370056093a04ec1f70d9202f419283c30f7a123c27185370d92006403d8c23028602744b4414389ca00b400c8143269514de09580c100fa0f52271c6a702120b6429b9476891f0d24456834687871b2405e832506c625a47a181390a790d8e26c934b0a8e3b2c2a241f7817a0c9411087fd043a21a410f88fb003600ac01780c301a6035c03d81f702560e0c41a83c312d104a601386c90252087410f802b005e034c06b812b07de240a0fbc0ab1f3602b2094c0270d92025c05e83250d56138c247860903ee04a41b194770a8e0424315436396c2139419cc62d004504a60fb86c90c12019409494770d46008c032812b01a603cc32882c1028a198477b8620825303cc04486c90d56006427294d72a3202ac2a081290cc60ae44838ed726f209343a88fa31c8a055480241f78ca2))) (q (q (ReplayFast.packedGroup 6 0xa4a3b86a3242e0f3c00d921f0cf6416a014c059017a0c9436488a10c96485c1e78051066224fc42f95370c62008c3de853b0256481406980c106f20b0401489d110c22364727895e80b30164466877513e901664248065017a0dac08b805900df1bac523405993920bf4a6e87850f0e1f943e880591559019608b864d127e0dac03286eb14ed01962b384eb09520e847fe8ff5245a540c8ea83b080b34b2c3488808808b005401fc2f51199009600a80bd06d60c940ae4015817a0c9401280150aba2dca014c64b0d56048409592e50182035405c85ec802b009400a86470c96025c01482d1007e011494c94b300fa01ec07281010186006c2ab921f05e2088c7ea8fd1080a3f4a022c023007e191c32582d1017a0c9435587bd008a016403285af119207f450385e925ca006409081b90c660f1c03884c91c59019605e8325007e011402c86470c961aac168806f012a4b94436833102420cfc319821700c902563de93ac80df1ef429d93ac80b3191c32582d107920164263888b0c3e336c0388e3e80b31b1c90b86470c961aac02c853b25ca172414e833f10da132c31980fb00c9016635585ed2a0604ac272810900b63b3a022c647269216b4489403f8d8e191c32580bd242e0c944e688a12696136446083cd29e251dc02980510c7a008c3de83c713ee1bac4f94029817a005436380250c8e192c04b832505fa0794014803f008a0164439809d05921d4c4b4806f012a21b406f83a50226008c3de920506f20a9c1328755091e269a06fc097002a009402c86c70c8e192c05e8325005200fc02282fd013a0b240f2947881573c746834095817a0c940f282fd013a0b243a9896900de3a340f2814b1cd501be94c929701ca09d411e89890fd619ac4eb4059802a192c0f2805900fa01ec07280c100323ed47c5812b0a05016604b8015004a02f417e81e500523cac3b0823b054e0c943238e2d10da0ce2022c1e505fa230426c921711424d2c44b8923073a53c426380530c1e51dc74587e90c6e1d947488685047500fe01486470c964d6c0f280bd064a09fc01f8679079238e40728fae807f00fc38c83a517a6530c68b403f817a1c64192827f017a0bf482f81e50d560b943c287870fca1f4445b91a50d2d00a6325804500d2079405e86c7242e191c32582fd0d5601c401f84d911424d2c01494f1073a51dc1f58813058e1cf40a388ca807f02f419282fd10e6224c0f282fd05c21e143f28dcb0dd63302012c0150c9651fc03882bd007e079400a864b28fe191c04b80bd064a0bf402c81fd00de0094a5981010aae025408989de812b0f0416494c30ea62c32012c1e5004a38b404e827f074625a2037c1fd03ca51fc0378e2d02260f044ef83a312d901bea59806d0202057c640874f21ee43cc1fc90f880b301644648097002a0af401f864b28fe02f419282fd00de17d4a6183c106e101be5ef866719a9016600a864b28fe191c04b80bd064a0bf436f81c5004a01bc13f805919f10096145802480df02f400a864b0dbe071415e947f0c8e025c19282fd00de02544e58117047101be0898e410dd6314201fc2bd002a192ca3f8647012e02f417e89db17b634c4038811311560b243c387530e122c241818d21007e1b7c2d681c519e601662b38e40807f191c325947f190239042b3935b19e50096a3f85ad0b66131c0b74015807e02f417e8325012e009400a80ab00b2077c034806f16660f043988bda80df08344718b6913b634c469781130b6900fe05e8015064a02ac04b806f007e009417e89dd16d62f746698d2d02260b240718cf501be012c8e88a350a0e0e7439e40df804a02f4192801500b202ae05e8325012e009401f801501be02ac4ee8b6b1a5a044c0f285e4815702f417e8325012e009401f806f002a037c0118069021a2ccc4c18b5716d202ac106838326b62d6c08a8e7d01fa3e32086c0bd05fa0c9404b8025007e005406f810d0782044c34589da821b179424a81e507062f6c1068f8d1f8e03f609f8f6281bf0c94a709387025e0e3c0158019005a08745c183c71352260c4cb89dd13b6278c10681e506ae433a00ac64d002901be00a864d004a02f4192806f03fa21b4331812f0046012c4708e4680df00540128ac5017a0bf4192806f00d202ac24a838f012e4d9c17b84870bc902ae5998b6b158223bc5b44095930627644cb89cb2852276a037cac5004a01bc046c02324ce04c2037c0bd05fa0c94012803f07aa088410e8869043e23ec1c1801b0056030c09791bf204a2c2c12b8ac080b321b4228403f80ea009400a8097007e008c03a86ab025e04c400c802d0182035405583f50cc6232476b8469087500fe0128097119e009e097849d00325462012c015012e009c02c92d709b2193436480bd064a1aac8f7934b082e10c41de94d10286151c752947703621644012886d01fa0dcca8c83c70392000c78c806b007e1324129901d08f602340ce806e811b3e341138e2a80df037c04a848d0e2a0174a82406b82c638b202cc027002a193404b80bd064a06243de805900ea54dc21b842500d6005402c8425086e02f4a9b807503121ef41928097004e193417e81d880d7043400140598d5602f43648189004e0c9404b94ed0f7a023400a864d05fa01ac153837300b206845b08091039212340c1806f03ee0cd47c48e2902aa) (ReplayFast.packedGroup 6 0x5a48d786290b3900fe00a8509007e008ca069387025e04c4a79802d01aa2ea2026c0150a1201d4228935b004e023400a8509007a01d4081803f0d560064a8c937d27c500f601e8075278a00f49168015004e02349ad803d012e025421280bd05fa0c9400a8027007e02349ad803d00d201d4284838f012e01641b991d110e203dc8d880950c9a46fc00e815f0a1216e402684cd26f202ac071900504a6000c7b98ffd1fea3fe47f5829101a1016605e8325002a02349ad80970a1200f41c78075007e009c07c91bf2362206c00d801d043a016402684cd01fa038c2f88fc681fb0d2c01e4059807a0054013808d26b6025c04a8425017a0054013803f011a00f4284838f064a4d6c04b809501f246c48df801b043a206c23b864d01fa48b40be807505fa0da40ae81630b76110402c81250a2e0eb48cc40fda45a14241c78075084a11dc0ae80e31ff2145c08640f9802a009c046803d26b6025c04a85090186031407c91af043e03f40ad864d017a0c9400a808d26b6025c284803d071e01d401f802705fa1b8ca9183f502bf038c46c816282b703040618379203e0d9a07ec03d2a6e030c10f8015011a4d6c04b8509235e009c01e80f9012a109432680bd064a0054046935b012e009c23b8509007a0e3c03a803f05fa057448b822302c6425c2ed9126812b14241c78075296601ec03e80e525320404036801b235e245c07e821d02ba088c80a841e807b4d6c0468027002a02f419282fd02be19345b980951a0e23d408b87c90f16056c5d9803d1949025605e8325002a02349ad8b73012a0054013803f011a4d6c0af864d098e14243a7816b176a502c5fe416b807e4d6c00a86f70e322f4c5e2839b0819057e05e832502be02345b9415f802a009c0b5816f02be02f41928015011a4d6c17e8027007e058c0b5816f0dee08da0b7c0bd05fa0c9400a8027007e02349ad943702c505ae05e82fd064a0054013803f011a4d6c260816396e6341c26a81631a9233740f281170bfd058e360815f17ce23d41648125041a353a0afc9d5217d057623b902d0a2e43da026c04d259d056e038855b1c81038e04e8487041a049481b903320623c0419490348173328c1a2408d8b4a320404640ab81c61d2c05c80ab0991023600a85090119048610f80d7299d04367b382231ec5038e8f4809d090e273410688e280531d2c092810d000600a47b3855504b62afa01fc0e30b5e320401f40ab90a22c4a037c5af0c9a197c3b5403f817a005428480e30b5e20bc055806f064a00fc0139441096a17e43a58cb716a22af2086c96903c6273207ed00320ce04cc86340e3817a0c9401f8b72815702f4192803f16e6198c78e403f807e510401f80e30202005428480aa81c7281c01f40b983ca13243a588510a6502ae2d7808d905e008a037c0bd064a17e40fe403f817a0c94562808d007e19340fe403f811a192c56280ab007e193403780bd11f60dcc1928015004e038c28492670262025c7da90ef21a240b4179809c80df02343258ac5015600fc00a8097004e005405e832505fa037c0f089691faa088c7e3864d008601ba046cac5015600fc01380150a1202f4192874f0172023407d80fd1f6a0274243887307b2083487b894f21a103f60f089691faa08c41118e4124d23f1a07dc64701be038e264874b02b6284206fcfb521c225a4155827e811b2b1400a85092532023205cc0150a1202f4192932d01ca1142056c29b11f609da055d37b017a0c94013803f070e0bf400a85b7203e14240b583b503fa14240378fb523d23d843a785111f6e127c02683950726168204bc5551a0d01be0f081e514222ae4a608afe80cb030c92b403f8b66140400a8509281a4d9c0af8022807b0b24362873a804f02f41928301007a01bc00a80270ab624fc01f93a5073a192c326806506d500f60378015004e15649b18a3c804f025c037803f002a142401e940d2592009a01ec06f012e02f400a8509064a02ac04b806f017a00542848325143a044c7b980231f3e01d40db8003042200f47ac40ab824a3dcc089901b0046061403a836d16e5025e01f89d280df00fc05e8015064a01bc04b895912ae257c4ae93dd12cd025e0378015017a0d84192803f10be2dcc04a891f14790256a178d0680df02f4192803f10be00542848095015601bc50e8957024a21447b985b9025e025c098406f802a02f41928509007e025405588f50fa61e2442f82fd114a01bc1b54027802a142401391c08157217c4ae87ef1ee604bc09894f3012f47042f48019018216bc0564095802a15544fa406b91221ad43c640599e12411c0ef87791c2a09d2022c5b1160500a60fe8f731f6a04942244015802a0dac00a8219004b00540128045005201642d4865f256500a601480bd064a0164450885f158a02f419282fd06d62abc035854f148101ae16486eb15521ee450d4029812a192c1b5893f00520e945564029817a192c49f8029064a0164450885f00d6198c055406b94fa07f450681e70aae48b40354095805202f419280591142217c17e8ff5012a192c49f856710c229f42d7905f1192283204ac0bd064a0164450885f00520dac56281fd1f5e1124032c6eb0fea2aa2014c0590d921aac01480650f7a4bb49d692f325ca180c14e4065aa6e008a014d5370046016436488a10c960cc409580d301aa)) (q (ReplayFast.packedGroup 6 0x8ac00494fe80271ab4355864f005206c435686ab0d6218f400981fd004e36746c786391b3e1a14474836b0e82078458d40278c7a013400980290362011c013404d8d5a1aac92940478c72032435586ad0d624e641b481fd0c4610b4023804d0d0a376c70782310072210c0708e090aa621da070c6af0d624d14512404d8d561ac41b5818b04621e52023ce0d1c0e375c14382310072095438587110f421df4a8080e11c16492c6d540278d5a1ac431e801303fa00a40d8863904ca011c31186ad0d5619541fb80271c1238146ed80bb25120952013c68506d608c46ea8dd301761ea43d287d90f8619cc37684b68027094c01486230362058c36d80130c72367c12c8d9d0d0a0a1c6cc80ef1b2e02ec3d4877d0fb20ad43778672802700a40d880131c0e18e4704868506d608c412b8dd4802718e412980290c4606c435686ab0d6219541fb825f04ca004c702803b01761e8c3d587170e264c2c12a8dad004e376a009c0290dba1ab435586db0d621a14474836b031608c41248dd11bf6009c6d3804d0226004a132c6ab0d6203e41958dfc84bf058c36d825984b20992014c1b102c61b6c6fa863d1be600a412f8265853609da12fc163036218f46f98df50052373c35686ab0d62210c182825b9bde092635582488053058c35686ab0d620964a94802703fa37c40198da504a600a212cc0532a51095611894be808f09546cb80471b1d095e0b186ad0db61ac40e5829b234607f20d8c6ab03620926358832a83631ab435582491b2a195421981b084ab00ec01c8dd2840b081442141638dba0964581825904b6058c12a8d8e82c7096412b86b104b21aac0b1825f122a1aac0f28d1884bf092435686ab0d5e1ac46998d0d16f24f849f58c3c84af096c35586b104ae0cbc12486ad054a4dec10242578492095a12dc6dd2a1a065212cc6b104921b7435586db04b20cac02642598d5a1aac35786b10755095e6e486dd0db636540a3804c84ab37140a38dae849f3134624866b188d058e0b182498d6203e20d8cdc902aa37fa0b1c1b10d561ac4a858249065610e40b14249aa16092415d82b910fa1aac12780d5131a356a127c24905760ae443e86ab0d620cac6ca83771b924ba424441b184921ab435586b103fa06c4421879483631ab40d842498d564e6211cc6ab108908b6116866f0cd235ba11bcd63108e3592116ca991ad1085e4218dae842b045c47c40c98e3229b45c580c9002a15eca3f8581069e1c643758c9916aa2062070c0e104b60ac20b5cf3f02d609547a24211a13639c2105c9af138108263139164840b1ba422041f981ca52cc310408181021bfa0fbc0810e5107c6040872082c7058c6ff41e78f661ec457882af143507661d381e5031612aa056c8690159062e186818a83933c7c64141b998ea47dc63141b79826075a0d8c2ef088d062e0c581978f3a028a0c5c1970316302418e80150b0a163a0d3c6ef1811062e07c818b003e12420cbc197031620ac00a858512f9065e37c86eb1761062e07c83f7003e062c375831c808301045ce884c83170fdc07c801f0719018e0f080628313160400a41878dae0052071c0e3002906163818eaa8307045c71e416f864a27140d3416d8a4a50320b5cf3f0972096486e416382a236d20afca45145d002e249800b0f4d03d644f801f02da131425e82f91e8d01aea3580f500d623a400f857902d103d686f931d01ea1c14a35857321be057c26d816282d351ac033858a82c71114265415fa8d6437c2d884bf0b16065422e847480d7346c08b8d1b00d60ddc17e93e918924904603877f0f22510c7218d8480d7058c6a190df113e01ac624835b06b212ec47b8ceb0e3250043e9878902be05a2035c06b11d2019c00f406b869a058c6a185b105b6301c07c806a82c751ac2d88579003e03e44748163069a516c6249133215905a64528c0682c70ddca3585790659057e18b880e82bb04e4399415b904e0eec42781f103f2149c18f40b388fa02ca040c0810dd21bc44a4408783c20daa040c0870102196c4a440878dde020446180810cb5020e85d84e70e6902060408083002a161400f86ab04be46f2041c9510dd6250a040c15b02ba00542a686ab0106020407c815f04be4acc9f185a902c605a42be8087036e04540c387430f061f34a6d84f30d2a0b7c44083a11105021e0438081104a20c44198117094e0e8427b87bb08a905a60b4883f104a20dc9ee882882d3020c04081b7022a061c3a187cd26e622244de88a282c7020c0408b731152478c41d415f82ba341c12f8f8482bb0c944e28375126a057c0d1815c82bf22cc37688a882bb219c376885a82b72544376891c821b1bac63c4103859e20b207ecdbb1b661a146df40f981f218144b740fb8af62dca07cc30d062e2ce437583da81c716145b940df99c22bba068d1ef017b225c6ad40ab9aa608345f64097806232cc95b40958e822c6a046c44f041d0166029804b087501366da86e0807f1b2c90b403da8921a346a3402986164c2a00ac03d0c960054519803e804f072c8c44015817a00542848325007a191c013886d025e192c0728022804f01349e2803d0c9602f401f9299002a14241c7804d011a4d6c3a78647004e0c9402c80fb0052037a02cc015007a192c363803f00fa01ec00c801b25321424026808d0d56071413a83790dbe) (q (ReplayFast.packedGroup 6 0x846754291804227fa145c02115690a1e0108b2685030084595427b8042357213cc0211b0909de0108cee84e30084626426b8042351a132c0211815097e0108c4884b700845c442378042301a116c0211405085e0108c03180e19ac60541cf80422c9c592866b165506960108eec832708b411b415782ae2c841578aea82af0aa41558c78819b0aa45d6406198760d5c5fa40218c0200842d781570cbe014a010c06100423bf2030c1571a6e0182010c5a502ae051403081df0dd2190c3ce92011232033401087cb0d661b44408876d0f024a1c4d18adb00c63022010c319004103362d281570dea051403086cf019a0c8a0c3c0452731055e4428446819b16ac0ba8193039d02a60228d5a814b2e34615409f802a1b7c44f837706fa16349368217052e12ea033c3a1019101162d88145008a096c1bc8067036616c40c3825906fa134417e80a9113e0294152809f0bc623dc15080cd0c5d02962d881572639027e03385c5030e0964033825b06f20df404f94510c9e06cc4bc80a9113e03645d1832b054215bc0d280a50bbe191435082ec80cf019c0c3425b8b62014c138931c84b3161400a41878caa4c740c385b106fa09c402942578aa2032212ac115125a155491e424d8afa0052124c5af00a507b60f6920e80e301c40644217842e08e62d285ea842f1dcc36b814c8427093421d80c8801731943758c668013002400541ff8012183202dc00900b507ce00481fe83d3002444641dd80120772058c0090161076e00481f283a300248e541c1801214c20dfc009256906c600491b88333002429c410f8012043a0c1c00929d9058e0048c5e82bf002498d4157801249720a8c00903a103f6004842a81df00243544057934a015a070c015121d028e18280a281770cac43140739d4e426409d903c80af15a46ad405380121b82010c0210d9e03242b2802100a6015c37894750da220440c18d0280af0cec48c4021804251cc30080090b5a186c3704021a8e600841c38060804351cc030802100a60cec06486cf0aca0ee2029c33b295501360a490a4808f25dc46b403987e2060427f40378ada0322019c4a9019100a61d280c8804f00242914013874e48344044011801e10ba004c0090d5a1b6c3588011009607f499081cd1c8d0046a858009087200440a880130012058c35686ab0db61ac46ec884300ea09f2008c6db02c6004413e80130d5a1aac358821680271abc35880270dd2004c4eb4027804e002436e86db01ca1dac40240278d5e002436e80271b7a1ba421b85ef0635009e21c80088027002436e8b02802301d4004400d880a0322004c0130362058c35686ab0472188c004800d0022364c6f68ddf16e21d7490c870b24a6058c03980371b650046355800d001208e431180130362058c35686db0d6200a40fe8253234606fc0088b71006637a414194fd0eb248643bd870b05620da492980268067058c5b886b10db61ab40fe91a3037e094c355880f0c4601340198369007201cc01b8db101fa066431b8db880731c2c38892190efa53f415882811bb900ce02686ab0d621b6c0b186ad03fa468c0df86230642009c385921929fa0cbc000402780e600dca8f40118d62002436d81630d5a00a40fe91a3037e09e4355800d101e08e43118013036236746c8868529fa367c3af86550c6e1eac1fb80e0801b004c0c5800d002209246ca4011845636c40a38dc6801b058c0c5825a801306c40b186ad0d561ac400481fd039a494412993210066014c0068df51b2636946f88db32616114c2038157019237cc0a784211bed00360068009039a4c8402980330d5a1ac40fe825324a208e400981b10d5600441158de91b46378c6d8930b08a6101c32a871d02ae1f1c6f2814f199a18dc2108e0e802306c4358800924a20734990805300661ab40fe825304721aac6ce8d871b2e4c2c229871d02ae19543e38d9907ee333431b8d9e801b1ac4004925103620734990805300661ab40fe82530472004c0b186ab101e003445a80111b3a361c6cb86852616114c6cf81570c6e3662008c6db0dba11e435686ab0d5e1ac40088de91b56380c6dd828303b60fdc03985710e2205f40af877d061e0ac437789a08023188c34280111bc638140cc86371c01004631181110e161c343d0871701764c2c6d686371b5100360b18df51b2636946f8800d022100260b180291b9e004c6ef81c11b2600e40d88b711bea1aac013880f0472188c35686af0caa00241fb82530c82004402b870b0e1a1e8490c874d042607a46fc86f1059218dc5428df310ee02ec3ff86c509aa0e2430340298d56004c013880f0472188c0d881630d5a1b6c01480471b3a364434294ff1b3e1d7c32a80090c6e1eac1fb827d01c33664a8080bb1b35011e11c86ab0026009c40780290c4606c40b186ad0db62dc40238de90d0a37ac32a80090c6e0fdc13e8de50c821c2c3d0926b0176379c9258de2808f08e43558013004e203c01480390c4653fc90c870b009a1702014c623002606c46c78dcd1bae06643428dd50c6e376a013c0270052363c1158dcc805308c4340402782c6364c6e782271bbd002611c86230d5a1aac32a83f70012004c0b186b1101e009c6e786f11085009e3118685004e363c6e68ddb033218dc6ea40278d5a1aac35882048013004c0d881631b3a37a46fa8dd716e2) (ReplayFast.packedGroup 6 0xa4c0438693032e499416f829d0f0e1f4405780de810f0a1c474808711d2028c1498f6f0226019c47493991ab6012413c82e30efe0594057829c82cb135435e8700815f16942bc85c328d602ba089c8e92732356c02482791ede028c17183110f0e0a743e884f70b4a170c2a6806b015f20e405740a3859208da009d3991ab601247b7829300420aec051811311d20af4009919507a5044e01080a3050e0dac0f182931ede4e646ad80490c9e007c08985fe81474e646ad8293009200847b78d1903b223a401080490c9e007c08988090f9209e41548f7f053a1af449388210bea077c38080a3046e0b3412f411389aa3dfc14e40cb924e059448a40bf89c216742cd93190a850156325801503121b5c02a85fb0b662324294837c80ab005402a80bf0c96191c08986d7004a3d548ec94f124bd015600a86d70d8e192c4e28113017e009407c80bd0c7a18c47aa837706fa05d42828963256607ec35380cb04de09a402a81dc82eb009427c81c303a102fe32589c501f2005436b8113017e0bd4012801509f613f40c49387235e167205fc0c5004a02f41f685a714cd02f605f80bc8227005436b870e817f02fc757834722a902fe1ad833f1d6102e607a8d5a81474e6405181790182035405c86a71ab616942e3859c81474e649a88d5b08b24e642d28145203a17142f584bd0ca900160028ca0811705cc0a2864f0d96022c741801f0af20f9c0a1854b048a465a045c32b02e605140518113004a014c024802701160df405f826f0af23eac1e482b906fe0bc2009c3a705c646543c387d1002505ce9cc804f1ab505a60b4827a81a346144c08b96817b4564759834f22c1009606880bd0b5a15dc012890e82d31bb413c41618b56014a089c1871ab5025e270859d0b9e1734835408f8b5605d413081730b3a023c35183990cc2025c0f794090c4102be05782d481eb193c079c6610b4a014a05dc91506ae1bac16691ff1a320b5c7139336815f03cc2134083815e013c05d85a50bd6020c2f440af8b4a171c2f585e924ce1164041c433003d013e0578083084e16940ba804f032102be04180af01ea109a057c2cf003e020c0b0803d0226249c21390df02ea0d142dc8349069a08f432482d1056a17dc32c87f70fe61f8c40f80af0dce09e4a10828a8227020c089842682c316940b04113859e16940ba8191069232441764083832e012404185f902260cac0fe82051f55044e04185a5003e12fc08981618b86179a089c083003e015c08985b91ede069442880ae8227020c00f84bf0471020e0798082816716942e184e10af2166c794859c8107020c48a817d009202cc0014083832e012416d832b015e2294164877f0f16020c2e18377069a044a041c0af01e647b42d2859f010617aa089c0f9022622ec135411381f21bac48a85bd053903ce8ff8093058d037e19d806709ed022e07c808b0112208c15840d98dd60aa2057c2370dd60992039ce35069e3f6a024c04900e609640898f6e809301cc12c8049022a109a039c113003e237c024c0490b624c74a3581fb0dae0124039811302d101ce98e946b0af215ec0f9404f8b620cac0fd4049a63a01240798379018616c414f818e809316c40c781a12662068402493eb246101262d8818f00924c740d081cf03e615e42958075029a16642f18373198e41c402280df113e24940d681610ba6036465182a10656165c493823f05da077c02780af089606f401081bf0d9a188c0398217049e108452e836327661f143ef87d90f2248e4339423f8d421a9411f41f38b620cb40fd41cfa63a16c40fd86d700910686024931d06ee01d436b804506f20b042d8818f035a49d40b18299052a4c7402483770a56227c847832d03e61a840c781ad06f206841538161012202ec17681df00e6249c10b81cf049e476c99d826283e7063c0d683790b2e068405d823f0d4a0bb430b815103e508fe32282b500e7249c03982c5047e47fa024d31d28a216c40c781ad008a096c25f804926be00642e1812d0045096e43580150659044e0c4828904b60c7c42a811283f70df402980f303f50c7e44b85ad263a4a5c0c7938702990a260c4832d04b73dec2bf831f10aa0624089c2890dd6096c089822c86ff00840f2891486e31bbc005436da8de304c2674209841245d21b4c3f709650d8e1fb84b086c30fdc1ee40c9881e03221adc3f901910d661ff80c8869f0ff40644347880203221a0c40301910cfe20380c8867b1024064433b8ace032219cc4ad01910cde1fd80c8866b102c064432f8ab6032209ec3d9019103b609e80ec8653062c4714323831640fa190c18b06e1002620d800885bb062c16e41658316059218fc04523ad08ee0c5823a863b124c97c40258a120092053c0a707910c6e07c90d68633188c3cf431783161202187c18b09050c360c5843c8617062c32e430983163b1a182c2271ca50bfe51d82ff144d0c0e377858885f342a436b90c285ef1bec00542f5aa6e0532178c0f910be3f62177c4a701910b86145827704b607647b64021804235b2127c021049d01ae010806a85af0084514403d804200f216ac02106fd0b4601089ac858f008453c42c5804224f215ec02128ad0aee01088068573008444e42b7804230d2144c02105110ad601087b48563008441e42a980422512152c02112a50a760108d428527))))) (q (q (q (ReplayFast.packedGroup 6 0x4b402340db8106003c756801f229a0cd41a3914f2296042c20a835d1cd101ae05f8083001e3ab4035914d066a0d1c8a7914b0a5e1e5a035c083017e01ac8a4804101b3131c2328463277502e605f800f019a020c18b80630d060002035c06b017e020c0078ead00b6007c066833d069e0cfc8a7914b229a14bc97b863d226a1f04023406b817e020c0078ead003e024c0668041043e00040359149067e453497b8317087d01ae04180bf001e3ab405c914b016a0094066821f00b6007c209914d066a453c2978ea300d502e6066821f000202fc041800f1d5a007c0498041068e453497b83171526007c8db40b5a8d2398405c91488127036405f800f003e0334311821f0002020c06d91530ca2024c18580b5062d036e31180db094219f206dc083001e3ab4311914b068e125c8a640d9802624440098623019a020c06d80df002a036433e8c130946128446940d98026037c00a80db0106010406c80e1036e453c8528155084a3ab2070c0130c46036c06f80d9265e03849c388950b45038606d80df01b2188c04180e1229e4124288915081c3004c066932f002a304c1b283f503560e542d140d9802600540668623043e00040418041297612bc0db80d881bf036c0668623043e0004020854d01be39340708421087210b4219820f01de075c23d849b01e645748b7916901d2041c22685190f361efc37b836881e701741478627209a45848aa915f01d214643db812303ed03be00980cd0c46087c00089390c4e413409d82f881c3000404184212975037e06d80cd0c46020c06f867d01aa128c2508131297a454206fc0cd0c46038206dc0df01b5038633e94af2461037e311845e81b739340668623043e0004041804101be0384077915320aa090406d40ef8002189c210904d01b710e4107813b01b5038600980cd0c46087c0008083008200540db94312976107439f40df81be1084212815881bf0334311821f00020104104943101be10cc06d85db22c2189c8b740df800221e42eb80dba152189c85840d9800221e410485110a1e4132066c013009a0a5c65580cb809a52bc1af40bf803e016c1af40bb868e452a05cc33f22990136041804d2929020e1a68377010502c6106822e815f25945f485bb17fd02a6323801281471bac1a88bac81172ec41578c08810b144c4b24083921e0106a5780130082020c3258869010a022c4bb8b970316000410689c30df21c92020c013010a022c04188fd00b6003c161897703160cbc0388eb50b022dd40518c170052010475740a380260214045805b12ee01c40c5800f010607d432382bf159a21a45cb8ea90346025e15580cc810b022c0424093846a0c64554408b8026096400f40858026020c47e808529c20d7ca37805b103616140ac4085802623f417583d7026d020e00980830b0a1c8a041c0132392007c00780850d8e191c36c858101062dd44bb8c17031601c40148e871d5e078c1e48b9d15990216009800f003e472447e808312ee071c0c580711d62253c1f9835d02a5020e009801f001e47241af88fd05d20b4c09788d680d70c2c023406383163ab487182312269003e4f88013252e007c02d835f001e03941a5807b00fa4a6401286c90032030c060817b05da1a9c0ed810f00c63c4c43d896b02920cec36b90b680c72dd44c88acd022a094202dc01307be0b3c00f8ca126a2004c035800f059e1b54031802503fe020c02d821309c202c40e893b880b7004c36f82cf00d6003c36a80b1003e02142d7836d10b2050c270805a810b131c07e84e10a89020e009806b059e003c36a80530c36194472a84e101dd01ae0ac806381ca4d42027c013002a0f84447403d8b5a0384009c013273100863d280848027004c6ad85ad0042051432a8013102a356a010cd5b009e018c01e80210026009413c829d04be02ec11b4063807a00848ff8d1901960b12010c0131ab616b4024803d122a051449380210bea0c8468c40579d6a456c1a79162807b356c009801f007a015c06c837a80af007c2d6815b00ae507201ec013003e0a941bd801304e608b400f805704ee01240f582810126000a009cd5b01163db4009826b0aaa135415b803d00d64e6402488e70f921f5428e85b90105004e0319399003e356c009864f10fe02ca009d3990026018c035808b05020a2c0b982710556007c324802104ba249a048c0d323e9018e031891480d7004c37580b900d6356c7b682772732018c48a8d830042007c02480910886249a048c4d51efe09aa045c6eb002501ae0138d5a80c7356c00986eb2732012403182770bf2008449385f506420a2a031c19700261bac04591ff00d6109c9cc804905160784a1280628117004c375939900920b6c01382e101e60082043c5a9012d01ae9cc80a92732004c6ad863f23fe01242d8818b03c20aac17287850ee2098c0488194802705a400985f90026021c2d793991ede01ac045825f0362013a045c29d11d20b5c9f0406ba732022c2e1806a8117021c47493991ede16bc045825f0596193c01082911efe170c0138029017e0af42a687d6810f4e6400f88f1124e009c14e8237050e0dac0c582792732080c027825e80274e646ad8013010e028c0b9825f015e0b441438279046e036c49340afa732021c00f86490025028e6c180f4810f004c6ad80f311d24e646ad80491ede) (ReplayFast.packedGroup 6 0x4a6471f40d18dda005404180f50c0a03f4079810b01a24d441af40d181a2005400980dd021e040e00a81028217004c07a810d002a004c07980dd0222042c087c35f021d044600a801301ba206ca37810f8dae4612085c0150216004c06e86d7117103ce009801501ea037407982e7021e328436b8ffd1e2a418a087c015002603d45c98af30b0a3ff408a899123425232086c64b10d103ce00a8013069a043414d86871726161432590f9043e23ec10e80c32286006c11891bf01e504361a680d18026005406e86d70c9643e48938227044603cc8a1842501ee4a3c9a880d081fb041c07e410b824e115a083c139027e3e7207ec605010602de00a854d01fa02dc1678ca12032052c7b840b78026005403a80b7020e2e4c8d085ef0bda52342c9817f1321041e0a490b481fb03ec71f814b1cf503ee0aa814f1f3902de00a835f28de0b3c0818ca1206a4d4405b881b208a08ac72e40f5802a016c05f800f01ea2e4c75f8071028103d60098011001e02fc02d857b01ea005403880f31d7e0cec57940f5802a003c05f805b12ee3afc8c28155216903ce00980dd0dae3b52077c1151dea0272076c18b05fd03a600a810c81c7002407c40e1802a0c0a06fc36b0dd6032206ec00901f2037475990ab028e3f7206ec013001203e48558fdd02963b9c405916a81b700bc659824706850366009854d0dae0be4709834f214d032e009801509b621bc48740c9802a21d2050c33b1d81027e19a8eb0807300f40128038806f0cbc01b8d2a812700544874091a96640e2041c015123501ce00a837080db192c0094055802601c471a86d71c8101262ae8012808f00544a0404583ca00a410a40158026005436b8044803f1f3c3f2801e808b027c009805501f201b412c80c90002032c0248509008a011c0508015086610e4210842d1fba38d47ed82f108fe02441c081110e161e841b086271fc619f406a808280db004c06580490a12015407c8045008e028403680150a9a02ec71a80931fb601cc09e851e8197032c009805501f20054050806b023a033621c831a8197015407c80490a1241b47b440918a12034c04881311fc2145c7b440c981420dd2049c181063a3f6419f8fdc8093011c02488410026012402380150af6341a024c06d022e004c024864d002601b4024824d04b2024c02a80f9002a03241298433087210842168fdd1c6a3f6c7ec8ae30006032c7d581e524361bdc69840cb80aa03e402280a110062d84000822b1f9d03260098049049a024c02a80f900da07f424a8faa8093004c049805501f2011c05080150192161c024806a8193004c0498055008e00542bd89310026005402a80f9014201ae03580bba96610d403e807b1fb23f74062801d06b60fbc7ed409386d6004c00a8093043102be47688a48143004c02a8047008a028413f80af06d502e60c580290519028600980b90142192c022806d002a153402a80470dd6259c5438a4700520b2407c8f0e8173004c0508647155902860098647008a01b402a80470142079405c8049134202ec08c91d28177011c6b040b9802602be0c5864b0e1e01aa050c013013e062c3258fab01ca01aa04fc055008e0124498408382620c6a037d0e721ca0d3c743406b80e238d2022c08300de0ddc023804523aa48140354045813e011404180a100de004c02380150b0e131c02a80f9017a14bc03540a181061c3a04fc37706fa482c9e240838026193400a86d30c9609341bb806b035e07a2037d37b06ee0df414b80a1058101b6009805501c6004c00a86d7002601540238083002a161c02480f9013e3f6403780711c6a01b421a8fdb06b63f72037c06f00aa011c511409f802601540238083002a161c02480f900de52cc1e48e350c8e01c45159469144e04f47ed406f8026020c023801500de02bc2c386d70026027c78e406f80de02be009805501c501be057805500de02a45bb801300de02bc32380550e5d01be00980af0106015402380b916b62d745af865f027a2dcc02485af00de11c451280711c7502e602a830100aa020c18380711332004c0418047002a161c2d7804900aa02bc09e80b9125a2614037865f08e238ea05cc013027a1b0400a854d0f9e1f243d787d50192396c28d40af80260154071804700aa02bc05c802928bd02e60098083008e00542c3804900aa15345c090090fce1f4427b945e815f004c0418047002a161c024805516da2d8c26a8029283e2e02049c57b1199020e009805501f60052035c013121a005202ac013064a0022026c0dd16c9011e00980150b0640e402a84fd0e56014a020c339006629c200fc56b0cad0026020800903162332004c0130012024c020801f0c9625ca00fc013009a002404980cd0082007c8e4835f06ce00544bf89c506ea05bc72681b312ca10e411280af024a0c14076401f802600243258013019a013400480930082007c2be896529c2032ca8994af246a2344655841104a609bc136842d086610844478047015e04940b0904f0352176c4f34047a0a604ec75b401f802603340268015095e51bc40d81588013033400486832951002603580bf0106003c756801f019a00040049149008e0c5c97b835d229a046c05d404780820dac06c80da801301ac05f8083001e3ab402d801f019a010419e834f067e453c8a5914d00124bdc4c982d30172)) (q (ReplayFast.packedGroup 6 0x187406e82370456133a045c2390542035c0458009031244d489d821d03aa00bc110817d06860fd4a748efb0399022e11c82a101ae087401781d5003621a415182210012062406481e701160d0c1c1817d07ea53a4121801d044e4b1c06e825722ce454c82a917304b3144c0e6425783261a145c3805d0626312a113d4e910d208e415082a301920024186830f00c60c8c0c981cd044e14349fc42438036035c061800903120324328809300f217f4312830d0466119c06e4239843e032400481890002083412180690072007404ccc0916762fe416e807e8073032400481890002083411c830902fa2f94045813d04ae44e401c8098847303241068651001206248dd92950c3a03740628ba10472189c0be8009031203241f9808b2271090e064822900120624000820d04860964754425b9abe1be401e4259829e3f3a121c08b0191083e0008243041e189c9ea40418082131c06e425182ca03f2127c22910d20c32126c01d0325091e114929506110916375804c848316e411fc5a50bd108f609e9162847345cc006915c813f08f411c8181013e458a11ec23d001a0cd4757423da2b60cfc75a423986b20d1c75a41a7834e044a11bc2371d620cf48aa4237866e0d047574233801a0cd41ac8eaf254e3ac2116c2ef014908ae0be86b8844f2d0c09341c3a4c2089a052c0a503862f22113c02b01820ec2076c0ed001503d637780f4844b197c3284141833e00a40d54067808e00a4033814084330834119807e8147037408390f8802b0054051408b802a022a04bc015012d085e00a82f6842b00541b64213802a14b2002c0150009055e00a8156814b005405241bb802a06ea0e3c0151755061600a81c68027061400941c9802a07220dcc0150371082600a89ec840b005456e4203802a2482100c0150629079e00a81e683ff00543cc41d3802a074a0b3c01502cd07ee00a946283ef005421141f59016004a0f9c01525cd07be00a83ae83d700541ae41e9802a25d20eec01509b9076e00a897683b3005492d41d7802a3be20e8c0151825073e00a8b92839b005416141cb802a2e3a0e1c015171906fe35b8012837b005465041b7802a26ca0d9c4c3002506c600a8990835b00542ea41ab802a305a0d4c015172d069600a8acc834300542c4419f802a2dd20cdc01512b5065e00a91ac83230054a72418f802a51ba0c4c0151b15061e00a948482ff23f4009417d9f02004a0bdc585002505e62be801282eb15ec00941738daa004a0b7c6d3002505a6364801282cb1b1c0094161802a31720adc01518d5055600a89b482a3005463b4147802a26e2005c0150015051600a8c588287005462d4141802a315a09fc015136d04ee00a835e827300546394137802a2d22093c0151699048e00a8c7c823b0054638411b802a31e208cc015174d044e00a8bac8223005415f410f802a0c9a086c01514a9042e00a8a58820f1b5c00940fd8db2004a07dc015157503d600a8a0881e7005457840e7802a2bb2068c015174902de00a8c6c80ff00545d8405d802a320a02cc01518e9013600a8c7a807b0054637403b8b02004a01ac015183900863778d7a803b193400940078026037400386d70c9a192c01e807f01ea3f4c0798ffb0042007471f810b0dc6080402c849901be08ac7e2822106aa468a00ec013004201fc003864b0c9a037417e872d003a53bc0258fc504020b6c06880c90132041c2b180b68043004c0798ffb01ea3f4c03f800701ba0bf439686d502a2072c0e68fc51f96017401a8e3f084a10c42ca8ff71fe63e747ff8c8901d6067c2458020806b004c03f81cb1f8a00bc00d80f31ff603d47e9803d04a6001c326801d04560dac01d8ff307a2112c2308003006a1dbc926804c807708ac073803b01f62d92079c01301fa03cc71f410b802603d47e9803d000e192c00e82db01a207b4064821d04563f1207ec0f51fa600f41298007084a10c47fb8ff3090a042c38b80fc8217004c07a8fd300fe53bc7e2828301ba3e740758007084a3fdc02f84311fe60bf439687a303e24f0c0cd8509071e3dc207ed31f00ea000a07dc2830e221df41c840f580fe03d48e88e3e81eb004c079c0dd05fa03ec396407f8026005401e80070c96037417e872d0dae00747d980f305b603440f6935101920874176835f00fe3f141698fe91fa6089c04c8b9724b638fc1068555025610944298be481e73ecc07980df002a3f4c07a81e5123503d600a8013000e192c8d690010c9a064a079c07f01e6032203fc013054e3ecc01e80070c9601fa079c013054e3ecc01e80070c96181403fc231044638fc7e2822100ea09d201ec0150026001c326801d057e3f4c211803d03fa3ecc3a086f90b1100f600a82db01a2079a00ecf9d0026001c2c1803d0a0e10c471f81551ff9001e00980dd05fa1cb4003801d1fee0d04a9b8e3e803b004c00e80dd0dae00e417e872d00a30cec023401d8026037436b935b0026005431e8fc50c8e188c003801d1c7e01fc800838b079e4ccc1e480511f66112c00182270c764f047e98757057e1c5c129876e803b004c1c591b1018a4bcc08d8647004a1e4a003c01301ba0bf43968ff3067a38fc03d801301e63f4c06e82fd0e5a3fcc19e8e3f252e000c19b8ff7000e3f1400e804b0a2a3ecc8008223063218ea079c0131fe6037417e872d067a) (ReplayFast.packedGroup 6 0x43403980d0810b00342938d0700122dcc07c817900a634ac03cc009001a149c4988b731a0e05e42a6863503ca007401b4053947a50bc544401f802a0034017817900a62334006802f0a4e05e42a686fb0016011c0318073003a23d408b801f023101ce00480f900c60b24362812527ce1e3417d820d0099018e004812680a716ec10b4041841a0d4c0398000805f01ac00a802f01c6131c06e8033000226c447d924710d2010c020836b00c608b40e7402f802a014c017894a80a7005401380e3001200bc1b5833901ba075c10a805300ca087c24b8001203e4dec0ed94bb00ee44d2029d2fd1cc2407c1cb82d9037d00be0138015203e009c2db801500d6038c09d8079044223ec10f8869043a3d7406180d700c600bc26783ef034a02f40b5846f00a501e62db80e326f6000409d800d0a9a0024088831702a606a40d28651044a480430e820d27de025c0099139069e44da020c0dd0672073c7344033806601e40208339125e337203cc36b19ce08345e2403385de00cc055836a80d7003403a800901f2009c00a843901761a64498405782760222013c027029a00342938090804f00540138057001224c400e818b001a02a4035405786d600544a64027801203e402b8015004d01ce4d888fb10d2018a02bc00d0012033201dc00910be066c7c9403797ce02bc690403180123d4a013c009126200340048f93036e011c0148fd924120c6a00ac009001a00ec01880f9002a3da40bd817f015200dc02b8047004e3f6401480fe804f003400480f9007605ec1e48a911f56009c2244057824a002c1a980c91a6a2dbc05c8cfc806f0054006800901f23f5c0a6818f27a500560068009006203e401d817b02fe02a400a89d7139a015c02380ef0052053490481b28063002407c803102fe00340bd803712020fcc0e880b51d59015e37781ac806f003401d8009002a00dc4eb817f02f6015c82681332151015e243813d00e500de006817b01760532018c009001a00ec00a803102f6038c0a680bb001900c64eb809d06a6084c08a8046802b16c4006817b24da0532006c05700120054018801d03fa003421b841d006e09440be836b00c2062c127808502a6439ca748513064501863b38094806300c40494037802a0442018c00d00621784640817d29e60562018c015022209440188061006e04f403bc157142a042c156836a80c3038c03b913a806f00dc0be80728063038c006825102fa39841209164801b094400480f9002a0024018807901ba00dc0309297002e04440068f5701e9003606e8079006202341b58033002a04440308093252e05f41ac800d0132060489c8a07040502661b580150222226c1019136811b037403c80610012005400b808d01c200da018c09301ba01e40c58009002a018404c8017a52a005c900932d0096070c018409980f20054088818b02fa026489d83090412055c090823c8133037403c818b02fa0d64006809922aa4e042f6409980f203740c594b300c102360be90e906b20034873946921c901e600a80370012044400e81fd0072037c02b80790e8243740ab86ef02261a3c09b4085801200540fe811102fa047c10490dc80f31bbc09c40578dd600da00ac00901f2005201cc18b01bd00560be8039002a0354098401580f205f401c9387002a015c128803729e604bc098802d0212034c0ec83f5068a19f404291711256076c5cf408980020c2c04681a8810b000418b820f035101e60be94e10071013e0ec81fa8073056400ac25100ae013c0ec81eb032e03dc0fd894700f200e400a83430d4203f201cc425007100560008037002a05f482494bb229602148a7407980ea013c07b81eb03b207ec128819700ae00040be8037270e04b40c68823005a05dc0d883f529761bbc0aa404f812600e421b804f00ea22bc2f7404f8096013c8df40158352076c1068014809f00e42188009009600744368437084a094c0be80c1018a03c40968a35032a17bc2e8804e8073094401c80fd0ca21a7433081f88073094403080dd012600e401381fe8073094403080dd02fa398401c80930ca21894233861d0e5609f2030c17d013d015e128805700f202240be8037001208744d888690242491ca74801b01b602640b2818500c245cc12790e9229e23ac94b81e5003a06aa0c2c165006e00248b3913921ce452c475823103ca3ac40d5801d252d01860b2817d006e00240c488eb00c2438c03181e5049a4a5a030c1a9039a0614336866f0a16007403093f9180106260be915304b241520b2c037046a03b60ed9152813353a492381211362062c07681d3046a076c82c8513230501e614a81f280af09441c14039846e015a01bc037007201b40048189019223ec0008219011500de0be8009031200dc01c809301fa059447d81eb0222065c32883f30c4a21e45bf80cb041500de01c803700f203740ff81ef049101e60be8251007200240c4800d06b2027c07b929d00f235048aa403782fa00da01cc251007101de1ac83370682037489b80771d5100e601c808b809a1be46bd40398072007406480090312022c000820d03aa01a404c41d583aa032400481890116117c10741d58072007406480090312022c000823901ae109420e81530452037437183f502fe096c2ee82108073022c11c80d7018600240c480c90ca200e412381530466))) (q (q (ReplayFast.packedGroup 6 0x442009c00700da0044031801300ee4dec720811502a9008674e8011003b0834029807e8023001c03680df00223b0400e89b103a23a749588edd0042083401c8c088043001c0368021003b004476080df055e013c7554011800e037c0368011003a0b3c08181bd1d3a397c17981a7055e3aac0cb8edd00aa08ba00ec00701be01b40418003003a0b74010401d800e003c06f806d1aca0abc755819703263b72008c6f900ad003e00e80078086003c02d803b01be005401b8025067601c400880a9005206a41578065000e23ec01c80b11d3900460088650805302a4021803700b606a401d80df00e2009419d8015001e117c0e386691db90046021800f002a016c01b80250676037c0388011015200fc0178045005200cc08a81b0806f010c05f800f002a037c01b80628077018c02180bf00b6003c06f80570075011600a8ec88087000c02180a9008a008408d4045808602a400186f90489010e00680df00c6020c08b80b8806b1bbc004402f81960502016c0cb037100ae06580ce8053032c05340258196067a00fc0cb1e69006606592a2802f032c68e40098106002400b80df0032032c0f2804700da00a4017813f27d600b401a4019802e000c08d401781be032c0048047002e00a403680030489005e06580090106079430787e90f120062004c0cb000604740238083022e01b419d80090196011c001811d00da0cec06f80150106045c00b929702023e7c1db8a07036d005e06580470676020c08b80328013032c03383c9002a3fd2001c003002e0032001c00301960074028400381be00540018661003a020c03881c51c82045c03140038196000c00b80830222079c00a8009163e2c1400e811706763f52004c017001a032c041800301be079c0f080090f0a00660158117008d002600e80710ec608ea001c00301bd001e19d80088007007c03180390106045c065801502220074311833b00e2001c0018018803f072c00bc0630106045c04180df217e020c27880de801301c4003c007032e4a6476e4007a28e236c0094003800601bc012400383ce011400b843708621094004801f00ea1bac065801d03fa011c06f804300c2045c00381290005007e02280df003e4d44025c06b00ad007e06580df03ce011400480470aaa07a400b801d03ee017c036807700721aec2128001002a0acc40d804b28ee03045d0867709a604ac0ae86871f9a48ac02b83330409002606581e7002e01b403b80390d7600740fb8425086210dc023806901be0054004805f003e0acc40d80c1174204ac8649005026641a202fc1df03c64d440d24009819607dc02380df03fa002400fc285002a42247da90f3014643dc075819d07520e7c276805f08fe0ca491581f1040e041404040178196011c06f8015001e4a5c00b807b00fa006c19d80c3010e02147da8117003e059c09b4085802a088c042824b1e6d021e00a89e106de5242042c015003e06847e380a90435011606f8015029254dc85b8f95008a42ca03cc8ff0cca3e540a78e7280df04ec0c7806e8017032c0238555001501ce33481c680df206c9a8406b8556069202bc05719865222032c0710025018e065804680b305a442e859c801b00340e5805880af0724089405580b600e4335806d17f5014e37586ef0225011627793a503b9010e4f0813680831bb405b403b80e20cec00a8ec080731bbc337866d024500de03880a0806700e402a403180720952009c039002500be01c878e805b00e42df400182e60002015c03905c9009e01c82fa804b043c000401f822e03ea00cc0711c8238cc19d81dc802b041c000400d8dde3442004c1a1055e0182000c015001a00240178031004a05d40bc852f0f7a000407c8019017a0cc41e4812b01a603040434019801a00c400480f9005e000400a85250a5e05e40ba8169004a264c03284c703ae04ac0af833110da007c0a9806f03364dec0dd400180620054006817902ea00044c9812b021200bc0e0852508d6075c032802b243e002407c802d0032131c012861502a600ec9bd81710276009a000c015001a00c4297817902ea05a4017800901ba03e405e80a90c3a184c0c181c100020424019812b078a0ecc06380d301aa06bc659867d00ae076ca4a4027805e0024328932d004d00c600a812f005a04c406a800d02da1dcc9c3853f0b4500be00a81f5001900160d780050275009e054800d002a117c004816f01f2060c0a9836b0192026c076401f81b2003200ac01f00da00544668015005e009c0a68009040201d494c807d01ca01ec061801b0d32487c4988960805f1bec0218027001a00240188047004a149c00580f9005e04940388e5300ea1a62017c00d0a4e00bc1b54031803e01b4018801f001a153401b836b0152011409c4037801a00be19c80dd086a053200fc015001a01ac01781790a4e007c01b80410016011c02986ed00c5014e8ee80438dee044a020c01500d600bc37d8037801a149c00480f902f22dcc683804300a601e44b28bd9008234aa00fc015001a00bc293800901f205e40358027003e2dcc68380730086014c01b896500822f6201bc00916e6341c02180530b7203e4006854d010a24c431a93e103c2079433f8ad3011e00da042c009285e2dca021c00916e603e4005815b021a03449f081a3008619fa039c00d0a4e341c0bc80850016) (ReplayFast.packedGroup 4 0x1be4031807f0d86083446e80f326f6058401687ad0e3e4c9409a87e70f1a1f4443280268013053c03180090df2002a004c093002a03242f985b102c6002465f86f902c201fc33188dd01e5002626985c300b10016003808b0192001402e8017181213a42b185551652357c6a2937b0165001602e80010116032400b8c090d8613a4106818726f6360467691e717764c9434a81350f1a009a000c00f000e01b4000808300060024002800f01be359c16e8d7a800b003c01a40018002174c04940018002153400880130f7a001442c81cf000a01e2008c007002200042a688f1002600642e5823e8027004c0004019801e00042a687bd000a04ac42c801f00f200940d580a5074e39d40a58e38802715340114011802204ec000854d00c615540e68078802300042a68cdf0045000600a80df000e006c74e801100da004c0cb801d0001004e003801b1d3a0064766801100da3b74313804d023619ac0a84001800e003c008806d023a000400d800900c6310c009814500560e9c764401b800e003c008800900da040c4d892471d823b740d4803900e6017200cc007001e0044004806d0042040c47d821d024226c49238eab00360664760801904ce012c764802d0cc602b2010c00f000e00440368021023a002403184171d920e9c0a280131132)) (q (ReplayFast.packedGroup 2 0xc000800903da087460480c9041a280403181b50062351400585630092357a005c015212d00260648c0909d22ca2002c00101161be40018063019201fc46e80f303da087400285630016012401e40058006032403f88dd01e608340a3801500c639f40b08b9d0322425a000c00f0116032400080050012) (q (ReplayFast.packedGroup 1 0xe00080530002001400180df0dde018c01c881d1b861fb43f0871f0dd6039c0a18b9d0081001600781cb00030004007800c8003001402e80050116) (ReplayFast.packedGroup 0 0x93000e00040bd84370ca50006003806d0006000407486ef0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30472 : (runProg 6 (evenMask 217) (s30472,get4 s30472 0) p30472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h91 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7166 u74 74),(R u1 Z3 1)⟩,⟨(R Z914 u84 84),(R (R Z5055 u120 120) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1825,(R (R (R Z5503 u91 91) u117 117) u120 120),Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4267,(R Z7400 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z5650 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2886 64),Z6793,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4594,Z7577,(R u1 Z389 1)⟩,⟨Z1396,(R Z5274 u120 120),Z1396,Z1396⟩,⟨(R Z2185 u74 74),Z5769,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3321,Z6904,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4942,Z7778,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5412 u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2280,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2280,Z2280⟩,⟨Z3564,(R Z7059 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3947,Z7202,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z5076 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u116 Z1852 116),Z5521,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2611,Z6721,Z2611,Z2611⟩⟩,⟨⟨Z288,(R Z4334 u91 91),(R Z7439 u80 80),Z288⟩,⟨(R u71 Z1172 71),(R Z5181 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5678,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6817,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4670 u127 127),Z7613,(R u12 Z499 12)⟩,⟨(R u12 Z1413 12),(R Z5304 u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2216,Z5796,Z2216,Z2216⟩,⟨Z3384,(R Z6933 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4964 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5433 u91 91),Z1723,Z1723⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6030 u74 74),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3642,(R (R Z7079 u74 74) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u84 84),Z7240,(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5097 u84 84) u91 91),Z1044,Z1044⟩,⟨Z1894,(R Z5578 u120 120),Z1894,Z1894⟩,⟨Z2656,(R Z6744 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),(R Z4458 u120 120),(R Z7469 u80 80),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5199,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R Z5704 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u57 Z3032 57),Z6852,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4722 u120 120),Z7704,(R u12 Z554 12)⟩,⟨Z1487,Z5335,Z1487,Z1487⟩,⟨Z2236,(R (R Z5813 u117 117) u127 127),Z2236,Z2236⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R Z4999 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5458 u91 91),Z1755,Z1755⟩,⟨Z2426,Z6194,Z2426,Z2426⟩,⟨Z3690,(R Z7099 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),Z7274,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5127 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z5614 u120 120),Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z6761,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4539 u117 117),Z7518,(R u7 Z337 7)⟩,⟨(R Z1312 u58 58),Z5233,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5740 u120 120),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6885 u74 74),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4915 u84 84),Z7749,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5378 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2254,(R Z5852 u127 127),Z2254,Z2254⟩,⟨Z3509,(R Z7039 u74 74),Z3509,Z3509⟩⟩,⟨⟨Z875,Z5027,Z875,Z875⟩,⟨Z1791,(R (R Z5478 u91 91) u120 120),Z1791,Z1791⟩,⟨Z2482,Z6410,Z2482,Z2482⟩,⟨Z3776,(R Z7134 u74 74),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7179,(R u1 Z13 1)⟩,⟨Z922,(R Z5060 u84 84),Z922,Z922⟩,⟨Z1833,(R (R (R Z5507 u91 91) u120 120) u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6650,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4279,(R Z7407 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5158 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5660 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6799,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4611 u120 120),Z7589,(R u65 Z427 65)⟩,⟨(R u12 Z1400 12),Z5279,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4948 u117 117),Z7791,(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z5417 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2291 u76 76),(R Z5958 u74 74),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3570,(R Z7064 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4063 u91 91),Z7206,(R u65 Z30 65)⟩,⟨Z975,(R Z5081 u84 84),Z975,Z975⟩,⟨(R u116 Z1856 116),Z5540,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2634 u52 52),(R Z6732 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z293,(R Z4343 u91 91),(R Z7446 u80 80),Z293⟩,⟨Z1193,(R (R Z5186 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2042,(R Z5690 u120 120),Z2042,Z2042⟩,⟨(R (R u121 Z2964 121) u125 125),Z6829,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z532,(R Z4684 u120 120),Z7627,Z532⟩,⟨(R (R Z1442 u84 84) u91 91),(R (R Z5311 u120 120) u127 127),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2221,Z5800,Z2221,Z2221⟩,⟨Z3390,(R Z6938 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4970,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z5438 u91 91),Z1732,Z1732⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6074,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3649,(R Z7084 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4138 u84 84),Z7248,(R u65 Z62 65)⟩,⟨Z1070,(R Z5102 u84 84),Z1070,Z1070⟩,⟨(R Z1920 u117 117),(R Z5584 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2695 116),(R Z6749 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4474,(R Z7485 u80 80),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5207 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z5708,Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z6859,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z4727 u120 120) u127 127),Z7733,(R u12 Z558 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5349 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2240,Z5838,Z2240,Z2240⟩,⟨Z3469,Z6987,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),Z5010,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R (R Z5463 u91 91) u127 127),Z1759,Z1759⟩,⟨Z2432,(R Z6310 u80 80),Z2432,Z2432⟩,⟨Z3707,(R Z7107 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4210,Z7289,Z141⟩,⟨Z1106,(R (R Z5135 u84 84) u120 120),Z1106,Z1106⟩,⟨Z1965,Z5632,Z1965,Z1965⟩,⟨Z2826,Z6770,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),(R Z4551 u127 127),Z7527,(R u7 Z341 7)⟩,⟨(R Z1336 u94 94),Z5241,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5746 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6889 u74 74),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4921,Z7758,(R Z625 u45 45)⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨(R u12 Z2258 12),(R (R Z5857 u117 117) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3524,(R Z7043 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z885,(R Z5039 u120 120),Z885,Z885⟩,⟨Z1805,(R Z5489 u91 91),Z1805,Z1805⟩,⟨(R (R Z2503 u80 80) u128 128),Z6430,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3783,(R Z7140 u74 74),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7192 u80 80),(R u1 Z17 1)⟩,⟨Z938,(R Z5066 u84 84),Z938,Z938⟩,⟨(R Z1844 u52 52),Z5511,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2587 116),(R Z6713 u74 74),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z247,(R Z4303 u120 120),(R Z7413 u80 80),Z247⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5665,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6805,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4620 u127 127),Z7593,(R Z436 u74 74)⟩,⟨(R u12 Z1404 12),Z5283,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2196,(R Z5779 u117 117),Z2196,Z2196⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4952 u91 91),Z7808,(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R Z5422 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3589,(R (R Z7071 u74 74) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4075,Z7219,(R u65 Z34 65)⟩,⟨Z982,(R (R Z5087 u84 84) u127 127),Z982,Z982⟩,⟨(R u116 Z1860 116),(R Z5550 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2642 116),(R Z6736 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z297,(R Z4364 u91 91),(R Z7452 u80 80),Z297⟩,⟨Z1203,(R (R Z5190 u84 84) u120 120),Z1203,Z1203⟩,⟨Z2052,(R Z5695 u120 120),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6841,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4696 u117 117),Z7639,(R (R Z544 u76 76) u91 91)⟩,⟨Z1447,(R Z5317 u91 91),Z1447,Z1447⟩,⟨Z2225,(R Z5804 u120 120),Z2225,Z2225⟩,⟨Z3433,(R Z6942 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z4981,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R Z5442 u91 91) u127 127),Z1743,Z1743⟩,⟨(R u126 Z2390 126),(R Z6118 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,(R Z7088 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u84 84),Z7253,(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R Z5116 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,Z5589,Z1931,Z1931⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6753,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,Z7497,(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z5213 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z5718,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6868,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4731 u127 127),Z7738,(R u12 Z562 12)⟩,⟨Z1557,Z5357,Z1557,Z1557⟩,⟨Z2244,(R Z5843 u117 117),Z2244,Z2244⟩,⟨Z3493,Z6993,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z847 65),(R Z5017 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R (R Z5469 u91 91) u117 117),Z1763,Z1763⟩,⟨(R Z2452 u127 127),Z6362,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,(R Z7120 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4239 u117 117),(R Z7297 u80 80),(R u12 Z161 12)⟩,⟨Z1118,(R Z5141 u84 84),Z1118,Z1118⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨Z2842,(R Z6783 u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),Z4564,Z7538,(R u71 Z361 71)⟩,⟨Z1355,(R Z5246 u127 127),Z1355,Z1355⟩,⟨(R (R Z2157 u46 46) u58 58),Z5754,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6893 u74 74),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z631,Z4931,Z7763,Z631⟩,⟨Z1623,Z5397,Z1623,Z1623⟩,⟨(R u12 Z2262 12),(R Z5862 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3531,(R Z7048 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z899,(R Z5043 u117 117),Z899,Z899⟩,⟨Z1815,(R (R Z5493 u91 91) u127 127),Z1815,Z1815⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3789,(R Z7146 u74 74),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7197 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5071 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨(R u116 Z2598 116),Z6717,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z270,(R Z4318 u91 91),(R Z7433 u80 80),Z270⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5671 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6811,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4663 u120 120),Z7605,Z459⟩,⟨Z1409,Z5296,Z1409,Z1409⟩,⟨Z2209,(R Z5784 u117 117),Z2209,Z2209⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R Z4959 u91 91),Z7823,(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5428 u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2336 109),Z6002,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3613,(R (R Z7075 u74 74) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,Z7227,(R u1 Z38 1)⟩,⟨(R Z994 u52 52),(R (R Z5092 u84 84) u91 91),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u116 Z1864 116),(R Z5571 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2646 116),(R Z6740 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4396,(R Z7458 u80 80),(R u7 Z312 7)⟩,⟨Z1210,Z5194,Z1210,Z1210⟩,⟨Z2057,(R Z5699 u120 120),Z2057,Z2057⟩,⟨(R u57 Z3022 57),Z6847,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4711 u117 117) u120 120),Z7690,(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5324 u91 91) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2232,(R Z5808 u120 120),Z2232,Z2232⟩,⟨Z3445,Z6961,Z3445,Z3445⟩⟩,⟨⟨Z773,(R Z4990 u127 127),Z773,Z773⟩,⟨Z1750,(R Z5452 u91 91),Z1750,Z1750⟩,⟨Z2401,(R Z6142 u74 74),Z2401,Z2401⟩,⟨Z3671,(R Z7094 u74 74),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),Z7264,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5122 u84 84),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z5603,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6757,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4503 u120 120),Z7508,(R u71 Z333 71)⟩,⟨(R Z1282 u91 91),(R Z5220 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2112 121),Z5723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),Z6877,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4906 u84 84) u91 91),Z7743,(R u12 Z566 12)⟩,⟨Z1581,(R Z5370 u120 120),Z1581,Z1581⟩,⟨(R u12 Z2249 12),(R Z5848 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3501,Z7005,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5474 u91 91),Z1773,Z1773⟩,⟨(R u64 Z2462 64),Z6386,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3756,(R Z7129 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4254 u91 91),(R Z7302 u80 80),(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),(R Z5148 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,(R Z5644 u120 120),Z1976,Z1976⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6787 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4579 u120 120),Z7557,(R u71 Z367 71)⟩,⟨Z1364,Z5261,Z1364,Z1364⟩,⟨Z2163,(R Z5758 u120 120),Z2163,Z2163⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6897 u74 74),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4936 u127 127),Z7771,(R u109 Z641 109)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5406,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2273,(R Z5866 u120 120),Z2273,Z2273⟩,⟨Z3546,(R Z7054 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z910,(R Z5048 u120 120),Z910,Z910⟩,⟨Z1819,(R (R Z5498 u91 91) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2535 121),Z6530,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3806,(R Z7154 u74 74),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7167 u74 74),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R Z5056 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1827,(R (R Z5504 u91 91) u117 117),Z1827,Z1827⟩,⟨(R Z2556 u117 117),Z6610,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,(R Z7401 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R (R Z5651 u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2887 64),Z6794,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4602,Z7578,(R u1 Z392 1)⟩,⟨(R u12 Z1397 12),Z5275,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2186 u74 74),(R Z5771 u120 120),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4943,Z7781,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2282,(R (R Z5871 u117 117) u127 127),Z2282,Z2282⟩,⟨Z3566,(R Z7060 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4052 u84 84),Z7203,(R u65 Z27 65)⟩,⟨Z971,(R Z5077 u84 84),Z971,Z971⟩,⟨Z1853,(R Z5529 u120 120),Z1853,Z1853⟩,⟨Z2613,Z6726,Z2613,Z2613⟩⟩,⟨⟨Z289,(R Z4335 u91 91),(R Z7440 u80 80),Z289⟩,⟨(R u71 Z1174 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5679 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4672 u127 127),Z7614,(R u12 Z500 12)⟩,⟨(R u12 Z1414 12),(R (R Z5307 u117 117) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2217,Z5797,Z2217,Z2217⟩,⟨Z3385,(R Z6935 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4965 u91 91) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5434 u91 91),Z1724,Z1724⟩,⟨(R (R u109 Z2347 109) u125 125),Z6050,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3644,(R (R Z7081 u74 74) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u84 84),Z7241,(R u1 Z43 1)⟩,⟨Z1049,(R (R (R Z5099 u84 84) u91 91) u120 120),Z1049,Z1049⟩,⟨(R Z1897 u45 45),Z5579,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2657,(R Z6745 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z4459 u120 120),(R Z7470 u80 80),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5201,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2071,(R Z5705 u120 120),Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z6855,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4723 u120 120),Z7723,(R u12 Z555 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5339 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2237,(R Z5814 u120 120),Z2237,Z2237⟩,⟨Z3454,Z6978,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),Z5000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5459 u91 91),Z1756,Z1756⟩,⟨(R u109 Z2428 109),Z6202,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3691,(R Z7100 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4178 u84 84) u120 120),Z7283,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5128 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1961,(R Z5616 u127 127),Z1961,Z1961⟩,⟨(R u126 Z2818 126),Z6763,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4542 u120 120),Z7522,(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5234 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),(R (R Z6886 u74 74) u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z602,(R Z4916 u84 84),Z7750,Z602⟩,⟨(R Z1603 u127 127),(R Z5379 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2255 12),(R Z5853 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3512,(R Z7040 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z877,(R Z5028 u127 127),Z877,Z877⟩,⟨Z1793,(R Z5479 u91 91),Z1793,Z1793⟩,⟨Z2485,Z6418,Z2485,Z2485⟩,⟨Z3778,(R Z7136 u74 74),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R Z7188 u80 80),(R u1 Z14 1)⟩,⟨Z924,(R Z5062 u84 84),Z924,Z924⟩,⟨Z1836,(R (R Z5508 u91 91) u127 127),Z1836,Z1836⟩,⟨(R (R Z2584 u52 52) u58 58),Z6654,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4280,(R Z7408 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5162 u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6801,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,Z7590,(R u65 Z428 65)⟩,⟨Z1401,Z5280,Z1401,Z1401⟩,⟨Z2191,(R Z5776 u120 120),Z2191,Z2191⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4949 u120 120),Z7793,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5419 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2292 u76 76),Z5962,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3572,(R (R Z7068 u74 74) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u91 91),Z7207,(R u65 Z31 65)⟩,⟨Z976,(R Z5083 u84 84),Z976,Z976⟩,⟨Z1857,(R Z5541 u127 127),Z1857,Z1857⟩,⟨(R Z2635 u52 52),(R (R Z6733 u74 74) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,(R Z4344 u91 91),(R Z7448 u80 80),Z294⟩,⟨Z1195,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1195,Z1195⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6835,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4686,Z7629,(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5312 u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2222,(R Z5801 u127 127),Z2222,Z2222⟩,⟨Z3417,(R Z6939 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R Z4976 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R (R Z5439 u91 91) u117 117),Z1734,Z1734⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6082,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3651,(R Z7085 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u84 84),Z7249,(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R (R Z5112 u84 84) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R (R Z5585 u120 120) u127 127),Z1924,Z1924⟩,⟨(R u116 Z2700 116),Z6750,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4477,Z7490,(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5208 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),Z5711,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3058 121),Z6864,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4728 u120 120) u127 127),Z7734,(R u12 Z559 12)⟩,⟨(R Z1499 u125 125),Z5350,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2241,(R Z5840 u120 120),Z2241,Z2241⟩,⟨Z3470,Z6988,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),Z5012,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5464 u91 91),Z1760,Z1760⟩,⟨Z2434,(R Z6322 u80 80),Z2434,Z2434⟩,⟨Z3708,(R Z7113 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4211,(R Z7293 u80 80),(R u12 Z155 12)⟩,⟨Z1108,(R Z5136 u84 84),Z1108,Z1108⟩,⟨Z1966,Z5633,Z1966,Z1966⟩,⟨Z2827,(R Z6779 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4554,Z7528,(R u7 Z342 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5242,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2136,(R Z5750 u120 120),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6890 u74 74),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z626,Z4927,Z7759,Z626⟩,⟨Z1611,Z5385,Z1611,Z1611⟩,⟨Z2259,(R (R Z5859 u117 117) u127 127),Z2259,Z2259⟩,⟨Z3527,(R Z7044 u74 74),Z3527,Z3527⟩⟩,⟨⟨Z887,Z5040,Z887,Z887⟩,⟨Z1808,(R (R Z5490 u91 91) u117 117),Z1808,Z1808⟩,⟨(R (R Z2504 u80 80) u128 128),Z6446,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3784,(R Z7141 u74 74),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7193 u80 80),(R u1 Z18 1)⟩,⟨Z940,(R Z5067 u84 84),Z940,Z940⟩,⟨Z1845,Z5512,Z1845,Z1845⟩,⟨(R u116 Z2589 116),Z6714,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z267,(R Z4310 u127 127),(R Z7416 u80 80),Z267⟩,⟨(R u71 Z1158 71),(R Z5173 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z5668 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4654,Z7594,(R u12 Z452 12)⟩,⟨Z1405,Z5292,Z1405,Z1405⟩,⟨Z2198,(R Z5780 u120 120),Z2198,Z2198⟩,⟨Z3359,Z6923,Z3359,Z3359⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4953 u91 91),Z7809,(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R Z5424 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2325 109),Z5986,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3591,(R (R Z7072 u74 74) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z4079,Z7220,Z35⟩,⟨Z984,(R (R Z5088 u84 84) u91 91),Z984,Z984⟩,⟨(R u116 Z1861 116),Z5557,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2643 116),(R Z6737 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z298,(R (R Z4367 u91 91) u127 127),(R Z7453 u80 80),Z298⟩,⟨Z1205,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1205,Z1205⟩,⟨Z2053,Z5696,Z2053,Z2053⟩,⟨(R u57 Z3019 57),Z6843,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4698 u120 120),Z7645,(R u12 Z547 12)⟩,⟨Z1458,(R Z5318 u91 91),Z1458,Z1458⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨Z3437,Z6949,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),Z4985,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5447 u91 91),Z1744,Z1744⟩,⟨(R u126 Z2391 126),(R Z6126 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,(R Z7090 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u84 84),Z7254,(R u65 Z71 65)⟩,⟨Z1076,(R Z5118 u84 84),Z1076,Z1076⟩,⟨Z1937,(R Z5595 u120 120),Z1937,Z1937⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6754,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4494,Z7498,(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),(R Z5215 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨(R u116 Z3105 116),Z6870,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4732 u127 127),Z7740,(R u12 Z563 12)⟩,⟨Z1560,(R Z5360 u120 120),Z1560,Z1560⟩,⟨Z2245,(R Z5844 u120 120),Z2245,Z2245⟩,⟨Z3495,Z6994,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R Z5018 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R (R Z5470 u91 91) u120 120),Z1764,Z1764⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3715,(R Z7123 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z164,(R Z4243 u120 120),(R Z7298 u80 80),Z164⟩,⟨Z1121,(R Z5142 u84 84),Z1121,Z1121⟩,⟨Z1972,(R Z5640 u120 120),Z1972,Z1972⟩,⟨Z2850,(R Z6784 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4570,Z7542,(R u71 Z363 71)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z5755,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6894 u74 74),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4933 u117 117),Z7765,(R u109 Z632 109)⟩,⟨Z1637,(R Z5400 u120 120),Z1637,Z1637⟩,⟨Z2269,(R (R Z5863 u117 117) u120 120),Z2269,Z2269⟩,⟨Z3533,(R Z7049 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z907,(R Z5044 u120 120),Z907,Z907⟩,⟨Z1816,(R Z5494 u91 91),Z1816,Z1816⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3801,(R Z7147 u74 74),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7198 u80 80),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5072 u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1849,(R Z5517 u117 117),Z1849,Z1849⟩,⟨(R u116 Z2599 116),Z6718,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z271,(R Z4322 u91 91),(R Z7434 u80 80),Z271⟩,⟨(R u71 Z1167 71),(R (R Z5177 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5673,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6813,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z465,Z4666,Z7607,Z465⟩,⟨(R u12 Z1410 12),(R Z5300 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2210,(R Z5786 u120 120),Z2210,Z2210⟩,⟨Z3376,Z6927,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R Z4960 u91 91),Z7826,(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5429 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6006,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3620,(R (R Z7076 u74 74) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,Z7234,(R u1 Z39 1)⟩,⟨(R Z996 u52 52),(R (R Z5093 u84 84) u91 91),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1866,(R Z5574 u120 120),Z1866,Z1866⟩,⟨(R u116 Z2647 116),(R Z6741 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R Z7463 u80 80),(R u7 Z317 7)⟩,⟨Z1222,Z5195,Z1222,Z1222⟩,⟨Z2058,(R Z5701 u127 127),Z2058,Z2058⟩,⟨(R u57 Z3029 57),Z6848,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4715 u117 117),Z7693,(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5326 u91 91) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2233,(R Z5810 u127 127),Z2233,Z2233⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z777 12),Z4991,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1752,(R (R Z5453 u91 91) u127 127),Z1752,Z1752⟩,⟨Z2407,(R Z6150 u74 74),Z2407,Z2407⟩,⟨Z3675,(R Z7096 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4163 u84 84),Z7267,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5124 u84 84) u120 120),Z1088,Z1088⟩,⟨Z1953,(R Z5605 u120 120),Z1953,Z1953⟩,⟨(R (R Z2743 u54 54) u61 61),Z6758,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4510 u127 127),Z7511,Z334⟩,⟨Z1288,(R (R Z5221 u91 91) u127 127),Z1288,Z1288⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5732,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3204 126),Z6878,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4908 u84 84),Z7744,(R u12 Z569 12)⟩,⟨Z1582,Z5373,Z1582,Z1582⟩,⟨(R u12 Z2251 12),(R (R Z5849 u117 117) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3503,Z7033,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),Z5023,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R Z5475 u91 91),Z1787,Z1787⟩,⟨Z2463,Z6398,Z2463,Z2463⟩,⟨Z3757,(R Z7130 u74 74),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4256 u91 91),(R Z7303 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5150 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R Z5646 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6788 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4582,Z7561,(R u71 Z370 71)⟩,⟨Z1365,(R Z5265 u120 120),Z1365,Z1365⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6898 u74 74),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z646,(R Z4937 u91 91),Z7772,Z646⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5407 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2274,(R (R Z5867 u120 120) u127 127),Z2274,Z2274⟩,⟨Z3547,(R Z7055 u74 74),Z3547,Z3547⟩⟩,⟨⟨(R Z911 u84 84),(R Z5050 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,(R (R Z5499 u91 91) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2541 121),Z6538,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3808,(R Z7158 u74 74),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7169 u74 74),(R u1 Z7 1)⟩,⟨Z919,(R (R Z5058 u84 84) u91 91),Z919,Z919⟩,⟨Z1829,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1829,Z1829⟩,⟨Z2560,Z6626,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,(R Z7402 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z5652 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z6795,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z395 1),(R Z4609 u120 120),Z7584,(R u1 Z395 1)⟩,⟨Z1398,(R Z5276 u127 127),Z1398,Z1398⟩,⟨(R Z2187 u74 74),Z5772,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3328,Z6906,Z3328,Z3328⟩⟩,⟨⟨Z663,Z4946,Z7787,Z663⟩,⟨(R u1 Z1672 1),(R Z5415 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2285,(R (R Z5872 u120 120) u127 127),Z2285,Z2285⟩,⟨Z3568,(R Z7061 u74 74),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4059,Z7204,(R u65 Z28 65)⟩,⟨Z972,(R Z5078 u84 84),Z972,Z972⟩,⟨(R u116 Z1854 116),(R Z5531 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2629,Z6727,Z2629,Z2629⟩⟩,⟨⟨Z290,(R Z4336 u91 91),(R Z7444 u80 80),Z290⟩,⟨(R u71 Z1175 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6819,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4679 u117 117),Z7619,(R u12 Z503 12)⟩,⟨Z1433,(R Z5308 u117 117),Z1433,Z1433⟩,⟨Z2219,(R Z5798 u117 117),Z2219,Z2219⟩,⟨Z3386,(R Z6936 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4966,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5436 u91 91),Z1726,Z1726⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6058,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3645,(R Z7082 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4130 u84 84) u91 91),Z7243,(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5100 u84 84) u91 91),Z1051,Z1051⟩,⟨(R u109 Z1899 109),(R Z5580 u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2665,(R Z6747 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),(R Z4466 u127 127),(R Z7479 u80 80),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5205 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2074,(R (R Z5706 u120 120) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4724 u120 120),Z7727,(R u12 Z556 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5345,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2238,(R (R Z5815 u120 120) u127 127),Z2238,Z2238⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R Z5001 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5461 u91 91) u120 120),Z1757,Z1757⟩,⟨(R u109 Z2429 109),(R Z6294 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3694,(R Z7102 u74 74),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),Z7284,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5131 u84 84),Z1103,Z1103⟩,⟨Z1962,(R Z5622 u120 120),Z1962,Z1962⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6764 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4543 u120 120),Z7523,(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5237,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z5742 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z6887 u74 74),Z3231,Z3231⟩⟩,⟨⟨Z605,(R (R Z4918 u84 84) u120 120),Z7751,Z605⟩,⟨(R (R Z1604 u91 91) u127 127),Z5380,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2256,(R Z5854 u120 120),Z2256,Z2256⟩,⟨Z3515,(R Z7041 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z879,Z5036,Z879,Z879⟩,⟨Z1796,(R (R Z5480 u91 91) u127 127),Z1796,Z1796⟩,⟨Z2491,Z6422,Z2491,Z2491⟩,⟨Z3780,(R Z7137 u74 74),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7189 u80 80),(R u1 Z15 1)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨(R Z1839 u52 52),Z5509,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6686,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R Z7410 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5163 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5662 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6802,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4616,Z7591,(R u65 Z430 65)⟩,⟨(R u12 Z1402 12),(R Z5281 u117 117),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2193,Z5777,Z2193,Z2193⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4950,Z7798,(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5420 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2293 u76 76),(R Z5970 u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3574,(R (R Z7069 u74 74) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,Z7211,(R u65 Z32 65)⟩,⟨Z978,(R (R Z5085 u84 84) u120 120),Z978,Z978⟩,⟨(R u116 Z1858 116),Z5542,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2637 u52 52),(R Z6734 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z295,(R Z4346 u91 91),(R Z7449 u80 80),Z295⟩,⟨Z1197,(R (R Z5188 u84 84) u117 117),Z1197,Z1197⟩,⟨Z2047,(R Z5692 u127 127),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6839,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4688,Z7633,(R Z541 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5313 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨Z3425,(R Z6940 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R (R Z5440 u91 91) u120 120),Z1735,Z1735⟩,⟨(R u126 Z2386 126),Z6098,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3653,(R Z7086 u74 74),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4143 u84 84),Z7250,(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z5113 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,(R Z5586 u127 127),Z1925,Z1925⟩,⟨(R u116 Z2706 116),Z6751,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4478,Z7491,(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5209 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5714 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6865,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4729 u127 127),Z7736,(R u12 Z560 12)⟩,⟨Z1553,(R Z5351 u127 127),Z1553,Z1553⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z3489,Z6991,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5467 u91 91),Z1761,Z1761⟩,⟨(R u109 Z2438 109),Z6350,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3710,(R Z7117 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4226,(R Z7294 u80 80),(R u12 Z156 12)⟩,⟨Z1114,(R (R Z5137 u84 84) u127 127),Z1114,Z1114⟩,⟨Z1968,(R Z5635 u120 120),Z1968,Z1968⟩,⟨Z2830,(R Z6780 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4556,Z7530,(R u7 Z343 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5244 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2145,(R (R Z5751 u120 120) u127 127),Z2145,Z2145⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6891 u74 74),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z628,Z4928,Z7760,Z628⟩,⟨Z1612,(R Z5387 u120 120),Z1612,Z1612⟩,⟨(R u12 Z2260 12),(R Z5860 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3528,(R Z7045 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z895,(R Z5041 u127 127),Z895,Z895⟩,⟨Z1813,(R (R Z5491 u91 91) u120 120),Z1813,Z1813⟩,⟨(R (R Z2505 u80 80) u128 128),Z6450,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3786,(R Z7144 u74 74),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7194 u80 80),(R u65 Z19 65)⟩,⟨Z941,(R Z5068 u84 84),Z941,Z941⟩,⟨Z1846,Z5514,Z1846,Z1846⟩,⟨(R u116 Z2590 116),Z6715,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z268,(R Z4311 u127 127),(R Z7418 u80 80),Z268⟩,⟨(R u71 Z1161 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5669 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6808,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4659 u117 117),Z7596,(R u12 Z453 12)⟩,⟨(R u12 Z1406 12),(R Z5294 u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2204,(R Z5782 u127 127),Z2204,Z2204⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z4956 u91 91),Z7812,(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5425 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2332 109),Z5990,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3593,(R (R Z7073 u74 74) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,Z7222,(R u1 Z36 1)⟩,⟨Z987,(R (R Z5089 u84 84) u91 91),Z987,Z987⟩,⟨Z1862,(R Z5558 u127 127),Z1862,Z1862⟩,⟨(R u116 Z2644 116),(R Z6738 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4376,(R Z7456 u80 80),(R u7 Z306 7)⟩,⟨Z1206,(R (R Z5192 u84 84) u127 127),Z1206,Z1206⟩,⟨Z2054,(R Z5697 u127 127),Z2054,Z2054⟩,⟨(R u57 Z3020 57),Z6844,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4699 u120 120),Z7688,(R u12 Z548 12)⟩,⟨Z1461,(R Z5321 u91 91),Z1461,Z1461⟩,⟨Z2228,(R Z5806 u127 127),Z2228,Z2228⟩,⟨Z3439,Z6950,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z770 12),Z4986,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,(R Z5449 u91 91),Z1746,Z1746⟩,⟨(R u126 Z2393 126),(R Z6130 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,(R Z7091 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4152 u84 84),Z7256,(R Z87 u74 74)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R Z1946 u46 46),(R Z5597 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6755,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4499 u117 117),Z7502,(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R Z5216 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5721 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),Z6874,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4904 u84 84),Z7741,(R u12 Z564 12)⟩,⟨Z1564,(R Z5362 u127 127),Z1564,Z1564⟩,⟨(R u12 Z2246 12),(R Z5846 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3498,Z6995,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5471 u91 91),Z1765,Z1765⟩,⟨Z2459,Z6374,Z2459,Z2459⟩,⟨Z3716,(R Z7124 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4248,(R Z7299 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5145 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R Z5642 u127 127),Z1973,Z1973⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6785 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4575 u117 117),Z7547,(R u71 Z364 71)⟩,⟨Z1361,(R Z5255 u120 120),Z1361,Z1361⟩,⟨(R (R Z2161 u46 46) u58 58),Z5756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6895 u74 74),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4934 u120 120),Z7767,(R u109 Z635 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5402 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2270,(R Z5864 u117 117),Z2270,Z2270⟩,⟨Z3534,(R Z7050 u74 74),Z3534,Z3534⟩⟩,⟨⟨Z908,Z5045,Z908,Z908⟩,⟨Z1817,(R (R Z5496 u91 91) u120 120),Z1817,Z1817⟩,⟨(R u57 Z2512 57),Z6514,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3803,(R Z7148 u74 74),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7199 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5073 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u116 Z1850 116),(R Z5518 u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2602 116),Z6719,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z284,(R Z4330 u91 91),(R Z7436 u80 80),Z284⟩,⟨(R u71 Z1169 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5676 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6814,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4667,Z7608,Z493⟩,⟨(R u12 Z1411 12),Z5301,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2212,(R (R Z5787 u120 120) u127 127),Z2212,Z2212⟩,⟨Z3380,Z6928,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R Z4961 u91 91),Z7827,(R u7 Z713 7)⟩,⟨Z1712,(R Z5431 u91 91),Z1712,Z1712⟩,⟨(R (R u109 Z2344 109) u125 125),Z6010,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3633,(R (R Z7077 u74 74) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,Z7237,(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5095 u84 84) u91 91),Z1023,Z1023⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨(R u116 Z2649 116),(R Z6742 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4422,(R Z7464 u80 80),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5196,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2061,(R (R Z5702 u117 117) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z6849,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4716 u117 117),Z7696,(R u12 Z552 12)⟩,⟨Z1484,Z5327,Z1484,Z1484⟩,⟨Z2234,(R (R Z5811 u117 117) u120 120),Z2234,Z2234⟩,⟨Z3447,Z6967,Z3447,Z3447⟩⟩,⟨⟨Z782,Z4992,Z782,Z782⟩,⟨Z1753,(R Z5454 u91 91),Z1753,Z1753⟩,⟨(R Z2423 u45 45),(R Z6154 u74 74),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3677,(R Z7097 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4166 u84 84),Z7268,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5125 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,(R Z5607 u127 127),Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),Z6759,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4518,Z7512,(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5222,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6880,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4911 u84 84),Z7747,(R u12 Z570 12)⟩,⟨(R Z1600 u91 91),Z5376,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u12 Z2252 12),(R Z5850 u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3505,(R Z7037 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z859,Z5024,Z859,Z859⟩,⟨Z1788,(R Z5476 u91 91),Z1788,Z1788⟩,⟨Z2472,Z6402,Z2472,Z2472⟩,⟨Z3763,(R Z7132 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4260,Z7322,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R Z5151 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5647 u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6789 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u80 80),Z4584,Z7563,(R Z386 u80 80)⟩,⟨Z1394,Z5268,Z1394,Z1394⟩,⟨Z2173,(R Z5760 u127 127),Z2173,Z2173⟩,⟨Z3318,(R Z6900 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4939,Z7775,Z652⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5409 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2276,(R Z5868 u127 127),Z2276,Z2276⟩,⟨Z3550,(R Z7056 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5051 u117 117) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1822,(R (R Z5500 u91 91) u120 120),Z1822,Z1822⟩,⟨(R u121 Z2542 121),Z6550,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3809,(R Z7163 u74 74),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7178,(R u1 Z12 1)⟩,⟨Z921,(R Z5059 u84 84),Z921,Z921⟩,⟨Z1831,(R (R Z5506 u91 91) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R Z7403 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5659 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2898 64),Z6796,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4610 u120 120),Z7588,(R u65 Z424 65)⟩,⟨Z1399,Z5278,Z1399,Z1399⟩,⟨(R Z2188 u74 74),(R Z5773 u127 127),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3335,Z6907,Z3335,Z3335⟩⟩,⟨⟨(R Z674 u46 46),Z4947,Z7788,(R Z674 u46 46)⟩,⟨(R u1 Z1674 1),(R (R Z5416 u120 120) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2290 u76 76),Z5954,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3569,(R Z7063 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,Z7205,(R u65 Z29 65)⟩,⟨Z973,(R Z5079 u84 84),Z973,Z973⟩,⟨Z1855,(R Z5539 u120 120),Z1855,Z1855⟩,⟨Z2632,(R Z6731 u74 74),Z2632,Z2632⟩⟩,⟨⟨Z291,(R Z4342 u91 91),(R Z7445 u80 80),Z291⟩,⟨Z1182,(R (R Z5184 u84 84) u120 120),Z1182,Z1182⟩,⟨Z2041,(R Z5689 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6828,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4683 u120 120),Z7623,Z519⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5310 u120 120),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2220,(R Z5799 u120 120),Z2220,Z2220⟩,⟨Z3388,(R Z6937 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4969,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5437 u91 91),Z1729,Z1729⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6062,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3647,(R Z7083 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u84 84),Z7244,(R u1 Z45 1)⟩,⟨Z1054,(R (R (R Z5101 u84 84) u91 91) u127 127),Z1054,Z1054⟩,⟨(R u109 Z1908 109),(R Z5582 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2694 116),Z6748,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4467 u127 127),(R Z7483 u80 80),(R u71 Z324 71)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨(R Z2077 u120 120),(R Z5707 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z6858,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4726 u120 120) u127 127),Z7729,(R u12 Z557 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5346,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2239,(R Z5816 u127 127),Z2239,Z2239⟩,⟨Z3458,Z6983,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),Z5007,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z5462 u91 91),Z1758,Z1758⟩,⟨(R u109 Z2431 109),(R Z6298 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3696,(R Z7103 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4187 u84 84) u127 127),Z7287,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5132 u84 84),Z1105,Z1105⟩,⟨Z1963,(R Z5624 u127 127),Z1963,Z1963⟩,⟨Z2825,Z6769,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4548,Z7524,(R u7 Z340 7)⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5744 u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3237 u61 61),(R Z6888 u74 74),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4920 u84 84) u127 127),Z7753,(R Z621 u45 45)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5381 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u12 Z2257 12),(R Z5856 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3522,(R Z7042 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z882,Z5037,Z882,Z882⟩,⟨Z1799,(R Z5488 u91 91),Z1799,Z1799⟩,⟨(R Z2501 u128 128),Z6426,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3782,(R Z7138 u74 74),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7191 u80 80),(R u1 Z16 1)⟩,⟨Z932,(R Z5064 u84 84),Z932,Z932⟩,⟨(R Z1843 u52 52),Z5510,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6698,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4302 u120 120),(R Z7412 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5164 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5663,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4618 u127 127),Z7592,(R u65 Z431 65)⟩,⟨Z1403,(R Z5282 u120 120),Z1403,Z1403⟩,⟨Z2194,(R Z5778 u127 127),Z2194,Z2194⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z4951 u127 127),Z7799,(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5421 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2294 u76 76),Z5974,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3575,(R (R Z7070 u74 74) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,Z7217,(R u65 Z33 65)⟩,⟨Z981,(R Z5086 u84 84),Z981,Z981⟩,⟨Z1859,Z5549,Z1859,Z1859⟩,⟨(R u116 Z2640 116),(R Z6735 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z296,(R (R Z4358 u91 91) u120 120),(R Z7450 u80 80),Z296⟩,⟨Z1200,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1200,Z1200⟩,⟨Z2049,(R Z5694 u117 117),Z2049,Z2049⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6840,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4691 u127 127),Z7634,(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5315 u91 91),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2224,(R Z5803 u117 117),Z2224,Z2224⟩,⟨Z3427,(R Z6941 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z4978 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5441 u91 91),Z1741,Z1741⟩,⟨(R u126 Z2388 126),(R Z6114 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3656,(R Z7087 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u84 84),Z7252,(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R Z5115 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,Z5588,Z1928,Z1928⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6752,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4485,Z7492,(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z5212 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),Z5715,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z561 12),(R Z4730 u127 127),Z7737,(R u12 Z561 12)⟩,⟨Z1554,Z5353,Z1554,Z1554⟩,⟨Z2243,(R Z5842 u127 127),Z2243,Z2243⟩,⟨Z3491,Z6992,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),Z5016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5468 u91 91),Z1762,Z1762⟩,⟨(R u109 Z2440 109),Z6358,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3712,(R Z7118 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4231,(R Z7295 u80 80),(R u12 Z158 12)⟩,⟨Z1115,(R Z5138 u84 84),Z1115,Z1115⟩,⟨Z1969,(R Z5637 u127 127),Z1969,Z1969⟩,⟨Z2836,(R Z6782 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4562,Z7535,(R u7 Z344 7)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5245,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2151,(R Z5752 u127 127),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6892 u74 74),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u109 Z629 109),Z4930,Z7762,(R u109 Z629 109)⟩,⟨Z1614,(R Z5389 u127 127),Z1614,Z1614⟩,⟨(R u12 Z2261 12),(R (R Z5861 u120 120) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3530,(R Z7046 u74 74),Z3530,Z3530⟩⟩,⟨⟨Z897,Z5042,Z897,Z897⟩,⟨Z1814,(R Z5492 u91 91),Z1814,Z1814⟩,⟨(R (R Z2506 u80 80) u128 128),Z6494,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3787,(R Z7145 u74 74),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7195 u80 80),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5070 u84 84) u120 120),Z943,Z943⟩,⟨(R u116 Z1847 116),Z5515,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2593,(R Z6716 u80 80),Z2593,Z2593⟩⟩,⟨⟨Z269,(R Z4316 u91 91),(R Z7419 u80 80),Z269⟩,⟨(R u71 Z1163 71),(R (R Z5175 u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5670,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6810,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4662 u120 120),Z7601,(R u12 Z456 12)⟩,⟨(R u12 Z1408 12),(R Z5295 u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2207,(R (R Z5783 u117 117) u120 120),Z2207,Z2207⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z4957 u91 91),Z7822,Z705⟩,⟨(R u65 Z1701 65),(R Z5426 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2334 109),Z5998,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3594,(R (R Z7074 u74 74) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4087,Z7223,(R u1 Z37 1)⟩,⟨(R Z992 u52 52),(R (R Z5090 u84 84) u91 91),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1863 116),(R Z5569 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2645 116),(R Z6739 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4388,(R Z7457 u80 80),(R u7 Z309 7)⟩,⟨Z1207,(R Z5193 u91 91),Z1207,Z1207⟩,⟨Z2055,(R Z5698 u117 117),Z2055,Z2055⟩,⟨(R u57 Z3021 57),Z6845,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4707 u127 127),Z7689,(R u12 Z549 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5322 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2230,(R Z5807 u117 117),Z2230,Z2230⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z771 12),(R Z4988 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1749,(R (R Z5451 u91 91) u120 120),Z1749,Z1749⟩,⟨(R u126 Z2394 126),(R Z6138 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,(R Z7092 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z4154 u84 84),Z7261,Z88⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z5602,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2735,Z6756,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4502 u120 120),Z7503,(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R Z5219 u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),(R Z5722 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3117 116),Z6875,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4905 u84 84),Z7742,(R u12 Z565 12)⟩,⟨Z1566,Z5364,Z1566,Z1566⟩,⟨Z2247,(R (R Z5847 u117 117) u120 120),Z2247,Z2247⟩,⟨Z3500,Z6997,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R Z5020 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R Z5472 u91 91) u127 127),Z1771,Z1771⟩,⟨Z2461,Z6382,Z2461,Z2461⟩,⟨Z3754,(R Z7128 u74 74),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4251 u127 127),(R Z7300 u80 80),(R Z189 u76 76)⟩,⟨(R Z1124 u94 94),(R (R Z5147 u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R Z5643 u117 117),Z1974,Z1974⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6786 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4578 u120 120),Z7548,(R u71 Z366 71)⟩,⟨Z1363,Z5256,Z1363,Z1363⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5757 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6896 u74 74),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z637,Z4935,Z7769,Z637⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5405 u120 120),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2271,(R (R Z5865 u117 117) u127 127),Z2271,Z2271⟩,⟨Z3545,(R (R Z7053 u74 74) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z909,(R Z5046 u127 127),Z909,Z909⟩,⟨Z1818,(R Z5497 u91 91),Z1818,Z1818⟩,⟨(R u57 Z2518 57),Z6518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3805,(R Z7153 u74 74),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7201 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5075 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1851,Z5519,Z1851,Z1851⟩,⟨Z2605,Z6720,Z2605,Z2605⟩⟩,⟨⟨Z287,(R Z4332 u91 91),(R Z7437 u80 80),Z287⟩,⟨(R u71 Z1171 71),(R (R Z5180 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5677 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6815,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4668,Z7611,(R u12 Z496 12)⟩,⟨Z1412,(R Z5302 u127 127),Z1412,Z1412⟩,⟨Z2213,(R Z5788 u127 127),Z2213,Z2213⟩,⟨Z3382,(R Z6932 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4963 u91 91) u120 120),Z7845,(R u7 Z714 7)⟩,⟨Z1720,(R Z5432 u91 91),Z1720,Z1720⟩,⟨(R (R u109 Z2345 109) u125 125),Z6026,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3635,(R (R Z7078 u74 74) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4119 u127 127),Z7238,(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5096 u84 84) u91 91),Z1032,Z1032⟩,⟨(R Z1893 u45 45),(R Z5576 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2651,(R Z6743 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z4450,(R Z7465 u80 80),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5198,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R Z5703 u117 117),Z2067,Z2067⟩,⟨(R u57 Z3031 57),Z6851,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4719 u117 117) u127 127),Z7701,(R u12 Z553 12)⟩,⟨Z1485,Z5331,Z1485,Z1485⟩,⟨Z2235,(R Z5812 u117 117),Z2235,Z2235⟩,⟨Z3449,Z6972,Z3449,Z3449⟩⟩,⟨⟨Z811,Z4993,Z811,Z811⟩,⟨Z1754,(R Z5457 u91 91),Z1754,Z1754⟩,⟨(R Z2425 u45 45),(R Z6166 u74 74),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3689,(R Z7098 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4167 u84 84),Z7273,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5126 u84 84) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,Z5608,Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z6760,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4531,Z7513,(R u7 Z336 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5229,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5739 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z6884 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4914 u84 84),Z7748,(R u12 Z572 12)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5377,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2253,(R (R Z5851 u120 120) u127 127),Z2253,Z2253⟩,⟨Z3506,(R (R Z7038 u74 74) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z864,(R Z5026 u120 120),Z864,Z864⟩,⟨Z1790,(R (R Z5477 u91 91) u117 117),Z1790,Z1790⟩,⟨Z2481,Z6406,Z2481,Z2481⟩,⟨Z3775,(R Z7133 u74 74),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4266,(R Z7398 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6790 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z4586 u127 127),Z7568,Z387⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨Z2183,Z5768,Z2183,Z2183⟩,⟨Z3319,Z6903,Z3319,Z3319⟩⟩,⟨⟨Z653,Z4940,Z7777,Z653⟩,⟨Z1659,(R Z5411 u127 127),Z1659,Z1659⟩,⟨Z2279,(R (R Z5869 u117 117) u120 120),Z2279,Z2279⟩,⟨Z3563,(R Z7058 u74 74),Z3563,Z3563⟩⟩,⟨⟨(R Z913 u84 84),(R Z5054 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,(R (R Z5502 u91 91) u127 127),Z1823,Z1823⟩,⟨(R u121 Z2547 121),Z6554,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z7164 u74 74),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30472 ok30472)
