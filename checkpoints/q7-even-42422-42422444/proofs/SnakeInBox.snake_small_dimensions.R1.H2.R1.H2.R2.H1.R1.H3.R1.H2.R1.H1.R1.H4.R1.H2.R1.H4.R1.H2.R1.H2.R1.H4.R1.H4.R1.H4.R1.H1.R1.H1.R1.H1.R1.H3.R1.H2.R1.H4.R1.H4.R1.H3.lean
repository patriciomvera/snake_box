import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s38073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1324083581899038754) (lf 139646432870424) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1679437) (lf 1144050653250650164) (lf 1679437) (lf 1679437)) (node (lf 16711999717) (lf 1103512765085892696) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887797105876965343236) (lf 125353386082328) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 1026915279751708712) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 8265096213702441074752) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107185) (lf 7674611227969055965204) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 125353386082356) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 954857684640104492) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882073) (lf 9150666042126304673878) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114718399) (lf 7969930276531855818784) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 918836583665713204) (lf 15235342531) (lf 15235342531)) (node (lf 1144034166482518174) (lf 1103489671583268896) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3326251) (lf 7969930296323065118788) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 10994466657705893576714) (lf 1008911876090232856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 8486421110491804434490) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723248842) (lf 6051207673089068548108) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647199) (lf 117656804573224) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 139646432870440) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 8855419045659984740416) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 6125057705276382412822) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044749778962) (lf 918836583665713163) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 532525) (lf 9150422824656682041388) (lf 532525) (lf 532525)) (node (lf 16711950553) (lf 1103463281961631756) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 1035933474257109044) (lf 14295867589) (lf 14295867589)) (node (lf 6778806339) (lf 1103475378334548006) (lf 6778806339) (lf 6778806339)) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 1117009263874179096) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 9150548933142830039098) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 7674593209172499939340) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 954857684640038923) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1026926274868150312) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 9150539935839179931724) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 972878684648833046) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1116994971229945914) (lf 5972893717) (lf 5972893717)) (node (lf 140200686117023) (lf 9371864818334892130348) (lf 140200686117023) (lf 140200686117023)) (node (lf 990912328639266970) (lf 1103478675661520916) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 7969930278730879074340) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 3489988632) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387799623) (lf 1026937269984591924) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 195719848542244) (lf 134702523875376) (lf 195719848542244) (lf 195719848542244)) (lf 3162443))) (node (node (node (lf 1188972293469110276) (lf 9060024344) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1062946280693907620) (lf 1035953265466703896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192721) (lf 9371972912422530613306) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 7969669061156398088212) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 102263909990452) (lf 11879587985) (lf 11879587985)) (node (lf 16577454265) (lf 1026938369496236072) (lf 16577454265) (lf 16577454265)) (node (lf 14564384919) (lf 9150593983432754987092) (lf 14564384919) (lf 14564384919)) (node (lf 25233924214) (lf 7305649331493499338784) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805797013) (lf 1035933474257109003) (lf 10805797013) (lf 10805797013)) (node (lf 106115691323553) (lf 8486484153190006341676) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114603735) (lf 1103496267982045206) (lf 17114603735) (lf 17114603735)) (node (lf 3277089) (lf 828759099868315690) (lf 3277089) (lf 3277089))) (node (node (lf 55528357437477) (lf 1026915279751708696) (lf 55528357437477) (lf 55528357437477)) (node (lf 1777861) (lf 1117012562409111604) (lf 1777861) (lf 1777861)) (node (lf 15504007367) (lf 1103490773108179006) (lf 15504007367) (lf 15504007367)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 1324114368627269666) (lf 963872580610506776) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535388872717) (lf 8043645209526441345082) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081637) (lf 6051198665889813790732) (lf 16712081637) (lf 16712081637))) (node (node (lf 11611021453) (lf 131950455947288) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 1144008871808172072) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 9150539929242110165056) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177937) (lf 936849887495585812) (lf 16175177937) (lf 16175177937))) (node (node (lf 29138736029715) (lf 126450682724363) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015911276699) (lf 1026915279751774252) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 9371972930014716657754) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 7674593222366639472676) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1008923973604081750) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1008908577555300404) (lf 1613893) (lf 1613893)) (node (lf 193520556769312) (lf 1103512761327796256) (lf 193520556769312) (lf 193520556769312)) (lf 3522861))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1116998268757737496) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 8043735281518988918842) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857051963562) (lf 6272586616372495335436) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 963872580610506792) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7674584207470803320854) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 963872583899070522) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 7896071249239915102252) (lf 69823216705567) (lf 69823216705567)) (node (lf 190221619183642) (lf 1103473177566429196) (lf 190221619183642) (lf 190221619183642)) (node (lf 3244301) (lf 936849888569327652) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919787536) (lf 1117015861950873696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295801989) (lf 954875276826345524) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1080981565829988376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 8486484160886587736122) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291535) (lf 828759097855049740) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 954875276826345512) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 9150621000632472748108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 7674566195271317061658) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 1144016568389681163) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866543) (lf 8412670155297269645356) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810651) (lf 1103496267847827476) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 117653515862040) (lf 12013838499) (lf 12013838499)) (node (lf 14430101703) (lf 1144030862041055284) (lf 14430101703) (lf 14430101703)) (node (lf 15369789637) (lf 1103492971191943216) (lf 15369789637) (lf 15369789637)) (lf 3375437))) (node (node (node (lf 145138219417616) (lf 9060122648) (lf 145138219417616) (lf 145138219417616)) (node (lf 1433647) (lf 1117019159478976536) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 9372026955618059157562) (lf 14027448525) (lf 14027448525)) (node (lf 17114718383) (lf 7969714097152671875092) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 112159246352436) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 1144034160575987752) (lf 12819259559) (lf 12819259559)) (node (lf 14430134423) (lf 9150611997831264501844) (lf 14430134423) (lf 14430134423)) (node (lf 16711884985) (lf 8781388857392947822624) (lf 16711884985) (lf 16711884985))) (node (node (lf 14832328853) (lf 1116998268757737483) (lf 14832328853) (lf 14832328853)) (node (lf 106115624206496) (lf 8412724198492798189612) (lf 106115624206496) (lf 106115624206496)) (node (lf 14698602703) (lf 1103473178505953306) (lf 14698602703) (lf 14698602703)) (node (lf 3162407) (lf 882806693846089776) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 1144008871808172056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 1080987063388209204) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 1103492972534120516) (lf 16040911015) (lf 16040911015)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 1035930175722176536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920055308) (lf 8855301948771138011194) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136355549855972) (lf 828743704692031500) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 13758472325) (lf 94567060045864) (lf 13758472325) (lf 13758472325)) (node (lf 16040583343) (lf 116553870114856) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8412679173491640680512) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 7674728321559367811092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981044251920580612) (lf 136348502523956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104466155454618) (lf 1144008871808237612) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564384981) (lf 9150612004428334268512) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1117010364661170262) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 1116994970222805044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101272273) (lf 134702523777060) (lf 15101272273) (lf 15101272273)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1035940071326973976) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 8855392020763685584954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 6125057699778824273932) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 94561490010123) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 1035930175722176552) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522516036) (lf 9371972915721065496640) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 981886982677020730) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575611) (lf 8486367059599694495788) (lf 12953575611) (lf 12953575611)) (node (lf 14832853203) (lf 1103490769752735756) (lf 14832853203) (lf 14832853203)) (node (lf 3162383) (lf 7453340379872779288612) (lf 3162383) (lf 3162383))) (node (node (lf 12953329809) (lf 1035953265466703883) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311429) (lf 1026932871938015284) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 1103500667102363686) (lf 1892579) (lf 1892579)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1035947767908483096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 8412724206189379584058) (lf 1695943) (lf 1695943)) (node (lf 13503584176538181550126) (lf 909828289194442764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 401425) (lf 1035922479140667403) (lf 401425) (lf 401425)) (node (lf 29140480991253) (lf 981901273039798312) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 8412679184486756958292) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 828759098794573850) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897410068490) (lf 963875879145439243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588751483038) (lf 9371900847131911159852) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832804045) (lf 1103472078725873686) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 136347495235608) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 1035945568885194804) (lf 14027382981) (lf 14027382981)) (node (lf 15906676901) (lf 134702926594110) (lf 15906676901) (lf 15906676901)) (lf 3490125))) (node (node (node (lf 352267) (lf 102263909990424) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1144050653250650136) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 8043699256020504772672) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 7010501419716539875348) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 116553870114827) (lf 3422773267) (lf 3422773267)) (node (lf 16577257623) (lf 1080989262411497512) (lf 16577257623) (lf 16577257623)) (node (lf 16577650839) (lf 8486484176279750525014) (lf 16577650839) (lf 16577650839)) (node (lf 1941725) (lf 7969741125347505913888) (lf 1941725) (lf 1941725))) (node (node (lf 14832377997) (lf 1026932874287022156) (lf 14832377997) (lf 14832377997)) (node (lf 5033730115) (lf 8855464070661142249516) (lf 5033730115) (lf 5033730115)) (node (lf 17114554527) (lf 1103492969715548186) (lf 17114554527) (lf 17114554527)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863))) (node (node (lf 94569074278532) (lf 116553870114840) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 1080989262411497524) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 1103496271203270726) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 918839882200645656) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 7896125300132025040954) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 253969) (lf 102263909990440) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 125351036878888) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 9371909865326282195008) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 6051252714582900473878) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 139646432870411) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 8043618180232095678508) (lf 532539) (lf 532539)) (node (lf 16711885015) (lf 9372063005305799114848) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1117012563415990362) (lf 1302683) (lf 1302683)) (node (lf 15369543875) (lf 963875879145439284) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 1103492970386636836) (lf 123709622460577) (lf 123709622460577)) (lf 3522869))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 26941055131685) (lf 1008922871206674456) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 8265105217603160948794) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 7674584201973245181964) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 837764098019508268) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 918839882200645672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307530389) (lf 9372026958916594040896) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 7674638250666331865110) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233367) (lf 1026922978682372154) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 14698569931) (lf 1103512759985618956) (lf 14698569931) (lf 14698569931)) (node (lf 3293455) (lf 7453376408669798318116) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079184) (lf 1117019159478976523) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687883331) (lf 1144026463994478644) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859747) (lf 1103489672254357546) (lf 1859747) (lf 1859747)) (lf 3227975))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1035951066443415576) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 6124994653782087483412) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 1144008872412823596) (lf 5436219409) (lf 5436219409)) (node (lf 12416606375) (lf 1117009263874179112) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419007622332438) (lf 9371927890719907987540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 7969930273233320935450) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 1008911876090232843) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 8855401020266358947884) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101288655) (lf 1103486372377247766) (lf 15101288655) (lf 15101288655)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 1712327) (lf 1008926169741606964) (lf 1712327) (lf 1712327)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231)) (lf 3260753))) (node (node (node (lf 1400971) (lf 117656804573208) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 918828887084204072) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 9150503900445091135552) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792661942320) (lf 828753600833699860) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 119856096297012) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 1144050653250650152) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 9150593984532266614870) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 972878685319921696) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120957017735308) (lf 963886877818667092) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 9371981911925203976236) (lf 14161584323) (lf 14161584323)) (node (lf 1008926177661403294) (lf 1103475377931894816) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3162411) (lf 936856486981271620) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 125351036878872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 1117019159478976564) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941351) (lf 1103500669518282826) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (node (lf 10847144907794660253730) (lf 864793387331960856) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 44535388921925) (lf 7527136375461634375738) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892581) (lf 5534689831825006821388) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 125353654517784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1035922479140667432) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 8412670166292385923136) (lf 15101206673) (lf 15101206673)) (node (lf 16175194321) (lf 828759098391920660) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 125351036878859) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 963864884029063212) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8412724223781565628506) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271870) (lf 828753601907441700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846487) (lf 1117009263874179083) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 954865381221548084) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1103490771094913056) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8781623070961850581072) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 10994520702001000833034) (lf 1026926274868150296) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724033677) (lf 9150503897146556252218) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723248810) (lf 6272568601973985820684) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 864793387331960872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 6272631657866327261206) (lf 2007267) (lf 2007267))) (node (node (lf 1252047977019793426) (lf 918836587893719098) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 434221) (lf 9371783753541599313964) (lf 434221) (lf 434221)) (node (lf 1117015867454570708) (lf 1103464381473275916) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326217) (lf 7969786163542802956324) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 1035951066443415563) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369609413) (lf 1080969471201902644) (lf 15369609413) (lf 15369609413)) (node (lf 6778806307) (lf 1103478676869480486) (lf 6778806307) (lf 6778806307)) (lf 3309887))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1144030862041055256) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9371909862027747311674) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897071) (lf 828755799320117260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600842271574581133446) (lf 963864884028997643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1035933474257109032) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 9371900864724097204300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 1071957876451164182) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 1116994970222805003) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 7896161321232462676012) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 134702523645972) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 8781587017975575740452) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 102258474024984) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504854511682) (lf 1035944469373550644) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1603336999258325028) (lf 1103486374122078256) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211))) (node (node (node (lf 145137145610244) (lf 2684551179) (lf 145137145610244) (lf 145137145610244)) (node (lf 1062946280693907596) (lf 1080989262411497496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 9150620990736868098106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 6051252713483388846100) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 105562176487476) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 1117010363385823272) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 9371954912317672259668) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307161176) (lf 7453223284083444187168) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805797005) (lf 1080969472745799744) (lf 10805797005) (lf 10805797005)) (node (lf 106115288670369) (lf 8855419034664868462636) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101255839) (lf 1103500666028621846) (lf 15101255839) (lf 15101255839)) (node (lf 3178789) (lf 7674638261661448142890) (lf 3178789) (lf 3178789))) (node (node (lf 55528894308389) (lf 1035922479140667416) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777873) (lf 1144034160575987764) (lf 1777873) (lf 1777873)) (node (lf 15504007335) (lf 1103496270666399806) (lf 15504007335) (lf 15504007335)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3391845) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 981886979388424216) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104516) (lf 8265006138411358617658) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974501) (lf 6124985642184786214924) (lf 1974501) (lf 1974501))) (node (node (lf 13758505101) (lf 136348502523928) (lf 13758505101) (lf 13758505101)) (node (lf 16040452267) (lf 102258474123304) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 9371900858127027437632) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 972878684514615316) (lf 16175177905) (lf 16175177905))) (node (node (lf 29138736029701) (lf 131950455947316) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015911211163) (lf 1035922479140732972) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792317210438565912) (lf 9371981937213971415130) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227907) (lf 7969741127546529169444) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1026938371845161046) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 1026922976333217844) (lf 55530505150531) (lf 55530505150531)) (node (lf 193520556703776) (lf 1103473179177041956) (lf 193520556703776) (lf 193520556703776)) (lf 3178801))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1144019866924613656) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 8265096210403906191418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 7453178237092054122508) (lf 1974509) (lf 1974509))) (node (node (lf 1302673) (lf 131950455947304) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 981886979388424232) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369429) (lf 8486529200181396406336) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 7969732112650693017622) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 963872580610506763) (lf 14429642899) (lf 14429642899)) (node (lf 11732417495893935505438) (lf 8043645201829859950636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 190221619118106) (lf 1103478675124649996) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260685) (lf 972878685588357156) (lf 3260685) (lf 3260685))) (node (node (lf 12953329823) (lf 1117015860944044043) (lf 12953329823) (lf 12953329823)) (node (lf 15369543813) (lf 963882476215304244) (lf 15369543813) (lf 15369543813)) (node (lf 1876195) (lf 1103490771497566246) (lf 1876195) (lf 1876195)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1117010363385823256) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8855419042361449857082) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291503) (lf 7674638245168773726220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 981896874993221672) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 9150666036628746534988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 7674584209669826576410) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404224882845061103626) (lf 918839882200645643) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866527) (lf 8486457131592242069548) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 1103500665894404116) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 7674638259462424887334) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 123151745089560) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 981902372551442484) (lf 15503843527) (lf 15503843527)) (node (lf 15369789605) (lf 1103496269726875696) (lf 15369789605) (lf 15369789605)) (lf 3391821))) (node (node (node (lf 1138699) (lf 9328558104) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1144040757645852696) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 9372062984415078187066) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 6125057704176870785044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 112155286732811) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 1026943867054456872) (lf 12819259543) (lf 12819259543)) (node (lf 118211661586583) (lf 9371981933915436531796) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 6494001599448057430048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832328845) (lf 1144019867529101376) (lf 14832328845) (lf 14832328845)) (node (lf 106115221553312) (lf 9150593961442522431532) (lf 106115221553312) (lf 106115221553312)) (node (lf 17114554583) (lf 1103475377529241626) (lf 17114554583) (lf 17114554583)) (node (lf 3211559) (lf 891813893100847152) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 102258474123288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99739700883462732043010058) (lf 1117015860944044084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 1103496271069052996) (lf 16577781959) (lf 16577781959)) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 1080966172666970136) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 9150449853951027707962) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960227) (lf 7010429357724455305228) (lf 16040960227) (lf 16040960227))) (node (node (lf 112711552835717) (lf 9060122664) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 117653515960360) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 8486466149786613104704) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 136347495333899) (lf 14295408787) (lf 14295408787)) (node (lf 104466155389082) (lf 7084387488397454164012) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043093) (lf 9371972933313251541088) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 7010528450110397169700) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 1026940568519524363) (lf 1319071) (lf 1319071)) (node (lf 11953940565910645915652) (lf 1144016568389681204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272225) (lf 1103486373316771876) (lf 15101272225) (lf 15101272225)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1117004865827602456) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 9150539925943575281722) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 828752500785184780) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 94567328546860) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 1080966172666970152) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522515988) (lf 8855473088855513284672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7969741119849947774998) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 1677910037) (lf 1677910037)) (node (lf 106115691405487) (lf 8855301941074556616748) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853195) (lf 1103492968776024076) (lf 14832853195) (lf 14832853195)) (node (lf 3211535) (lf 7674701308757696561188) (lf 3211535) (lf 3211535))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182341) (lf 1035940071326974004) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1117012562409111576) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 936849886958714892) (lf 16175194343) (lf 16175194343))) (node (node (lf 663569) (lf 1080958476085461003) (lf 663569) (lf 663569)) (node (lf 3557072917) (lf 1008922871206674472) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 8855401042256591503444) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 7674638252865355120666) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550660251) (lf 981890277923356683) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1103473178237517846) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 139646432772120) (lf 12013887651) (lf 12013887651)) (node (lf 14564253893) (lf 1080981565829988404) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 134703329247300) (lf 15369543845) (lf 15369543845)) (lf 3178833))) (node (node (node (lf 614411) (lf 105562176487448) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 94561490010152) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 8412634137495366893632) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 7453223277486374420500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 117656804573236) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 1117018059967332392) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076770979996205891734) (lf 8855419057754612645974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16376496348) (lf 882806692772347936) (lf 16376496348) (lf 16376496348))) (node (node (lf 14832279693) (lf 1035940071326973963) (lf 14832279693) (lf 14832279693)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 17114521807) (lf 1103500666297057306) (lf 17114521807) (lf 17114521807)) (node (lf 3326247) (lf 7969930285327948841008) (lf 3326247) (lf 3326247))) (node (node (lf 125355869642914) (lf 117653515960344) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893214411) (lf 1117018059967332404) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 1103500669249847366) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508196) (lf 954868679756480536) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793849541) (lf 8043699252721969889338) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251))) (node (node (lf 385041) (lf 105562176487464) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 126450682724392) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8265123235300205346880) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 828750302432985110) (lf 811059) (lf 811059))) (node (node (lf 47830433718291) (lf 864793392096739386) (lf 47830433718291) (lf 47830433718291)) (node (lf 483381) (lf 8264979109117012951084) (lf 483381) (lf 483381)) (node (lf 15101272277) (lf 9372026978707803340900) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 981890277923356724) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013430876934635680) (lf 1103496268921569316) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162431))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 3288703019) (lf 1026937269984591896) (lf 3288703019) (lf 3288703019)) (node (lf 7449747535) (lf 8412679170193105797178) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 954868679756480552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 117112149942421) (lf 9372062987713613070400) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 7969786155846221561878) (lf 2007253) (lf 2007253))) (node (node (lf 5972893719) (lf 1026922976333217803) (lf 5972893719) (lf 5972893719)) (node (lf 12953575583) (lf 8043699245025388494892) (lf 12953575583) (lf 12953575583)) (node (lf 14698569883) (lf 1103464382010146836) (lf 14698569883) (lf 14698569883)) (node (lf 3326223) (lf 7674737337554715590692) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1144040757645852683) (lf 1335331) (lf 1335331)) (node (lf 1468220762757849154) (lf 963886874261880884) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1876069) (lf 1103490771766001706) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1080987063388209176) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 8486529196882861523002) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 6493929535256949604372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 1144008871808172043) (lf 10805715085) (lf 10805715085)) (node (lf 12416606359) (lf 1144030862041055272) (lf 12416606359) (lf 12416606359)) (node (lf 14564384979) (lf 8412724220483030745172) (lf 14564384979) (lf 14564384979)) (node (lf 2023639) (lf 6125057710773940551712) (lf 2023639) (lf 2023639))) (node (node (lf 14698373275) (lf 1026926277217255488) (lf 14698373275) (lf 14698373275)) (node (lf 1441187619047604256) (lf 9371909854331165917228) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114603739) (lf 1103489670912180246) (lf 17114603739) (lf 17114603739)) (node (lf 3178785) (lf 1071957877524906022) (lf 3178785) (lf 3178785))) (node (node (lf 29139809902627) (lf 954857684640038936) (lf 29139809902627) (lf 29139809902627)) (node (lf 1777863) (lf 1026940568519524404) (lf 1777863) (lf 1777863)) (node (lf 13208400242012121219142) (lf 134704671424600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673))) (node (node (node (lf 1663115) (lf 117653515730955) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 954857684640038952) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 9371864829330008408128) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723467824) (lf 7674593213570546450452) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 123154362794036) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287171734) (lf 837764092583641132) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106603545) (lf 9371954913417183887446) (lf 48934106603545) (lf 48934106603545)) (node (lf 210015244697662) (lf 1071957877122252832) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 120956615032972) (lf 1008922874092453972) (lf 120956615032972) (lf 120956615032972)) (node (lf 15235326147) (lf 9150666019036560490540) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465285902494) (lf 1103478676466827296) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3195179) (lf 936857586492899398) (lf 3195179) (lf 3195179))) (node (node (lf 125355869642884) (lf 126450682724376) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698537163) (lf 1144040757645852724) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 1103512764146368586) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 1324114368224616482) (lf 918836583665713176) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535388921869) (lf 7822284280641524072506) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974503) (lf 5682263784414951669772) (lf 1974503) (lf 1974503))) (node (node (lf 9731940485) (lf 126452897726488) (lf 9731940485) (lf 9731940485)) (node (lf 16040468655) (lf 1080958476085461032) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 8486457142587358347328) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 7674638249566820237332) (lf 16175194289) (lf 16175194289))) (node (node (lf 7748434236364146507923) (lf 125353654517812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341787) (lf 981879282806980652) (lf 4228341787) (lf 4228341787)) (node (lf 53332287332377) (lf 8486511200076538052698) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 7305658340891777351716) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 963872580610506804) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 1103496268653133856) (lf 53332287299617) (lf 53332287299617)) (lf 3391789))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 1035933474257109016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 9371864826031473524794) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723052202) (lf 6493929530858903093260) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9961593105864873607178) (lf 125353386082344) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91882494649641645491159056) (lf 918836583665713192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 9371927879724791709760) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 6493992586751244533782) (lf 2007251) (lf 2007251))) (node (node (lf 1252047977422454807) (lf 954865384644313146) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1103466580496564236) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 882806693040783396) (lf 3178765) (lf 3178765))) (node (node (lf 10625612834976808763408) (lf 1035951068926492768) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13758931077) (lf 1116998268757737524) (lf 13758931077) (lf 13758931077)) (node (lf 6913024067) (lf 134702523793446) (lf 6913024067) (lf 6913024067)) (lf 3326271))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 1008923970718318616) (lf 3288702989) (lf 3288702989)) (node (lf 14027448519) (lf 8265123232001670463546) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 7453250294686092181516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 963864887586111532) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 1080969471201902632) (lf 1532083) (lf 1532083)) (node (lf 9003002018649834406036) (lf 9150593979034708475980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7969930271034297679894) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421454868) (lf 1116994971498381370) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819325087) (lf 8043735273822407524396) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1103489670777962516) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 105557411561496) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 1080980466318344244) (lf 13893165251) (lf 13893165251)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244363))) (node (node (node (lf 145138219352068) (lf 94567060045848) (lf 145138219352068) (lf 145138219352068)) (node (lf 1062944631225090188) (lf 1117018059967332376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 9371981919621785370682) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040911023) (lf 828750302298767380) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 105557411659787) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 1008926169741606952) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 8486529211176512684116) (lf 135804250415255) (lf 135804250415255)) (node (lf 25233924184) (lf 7674584212968361459744) (lf 25233924184) (lf 25233924184))) (node (node (lf 14832378011) (lf 1080969471201902603) (lf 14832378011) (lf 14832378011)) (node (lf 106115624272048) (lf 9150566939844758159404) (lf 106115624272048) (lf 106115624272048)) (node (lf 17114603727) (lf 1103512760656707606) (lf 17114603727) (lf 17114603727)) (node (lf 3195173) (lf 7969786166841337839658) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 1080958476085461016) (lf 55528894341157) (lf 55528894341157)) (node (lf 118761216065732) (lf 1026943867054456884) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577847527) (lf 1103500668712976446) (lf 16577847527) (lf 16577847527)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1008908577555300376) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 8412580091001303466042) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040037) (lf 6272559594774731063308) (lf 2040037) (lf 2040037))) (node (node (lf 112711552868493) (lf 136347495104523) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 105557411659816) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8043744292016778559552) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 1071957876316946452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 131948911951883) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 1080958476085526572) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900403601495457816) (lf 8486529217773582450784) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3260675) (lf 8781397866791225835556) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1035930175722176564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 1103475378200330276) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211569))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 963882476215304216) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 8412670162993851039802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 6051252709085342334988) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 136348502523944) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1008908577555300392) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 8855464081656258527296) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 6494001593950499291158) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 981886982408585274) (lf 14429708439) (lf 14429708439)) (node (lf 11732696719620923834398) (lf 8265006130714777223212) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1558295504352788506) (lf 134702523580428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 1071957877390688292) (lf 3293453) (lf 3293453))) (node (node (lf 15100813471) (lf 1117015862219309152) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 981896874993221684) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1144031961552699416) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 9150566947541339553850) (lf 1695947) (lf 1695947)) (node (lf 13503521126143398363182) (lf 7969786150348663422988) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1026932871938015272) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9372062994310682837068) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 828753601236353050) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404368998033136959498) (lf 954868679756480523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325167) (lf 8855392013067104190508) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1103512760522489876) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7969786164642314584102) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 125351036780568) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 1008923970718318644) (lf 15503909063) (lf 15503909063)) (node (lf 125909316706469) (lf 1103500667773452336) (lf 125909316706469) (lf 125909316706469)) (lf 3440973))) (node (node (node (lf 106507) (lf 102263641554968) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1117024657037197336) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 7822338327135587500096) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452463) (lf 6272631656766815633428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 112159514787892) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1117015860944044072) (lf 12013854871) (lf 12013854871)) (node (lf 16577650887) (lf 9150666041026793046100) (lf 16577650887) (lf 16577650887)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 10805747853) (lf 1144019866924613643) (lf 10805747853) (lf 10805747853)) (node (lf 1597507) (lf 9371954890327439704108) (lf 1597507) (lf 1597507)) (node (lf 14698602655) (lf 1103478676064174106) (lf 14698602655) (lf 14698602655)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 105557411659800) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 1144037459110920244) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781927) (lf 1103500669115629636) (lf 16577781927) (lf 16577781927)) (lf 3277145)))) (node (node (node (node (lf 9518817198302440800260) (lf 3359079) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 2751782949) (lf 1116994970222805016) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 9371810782835944980538) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040960171) (lf 7231790286609372577804) (lf 16040960171) (lf 16040960171))) (node (node (lf 13758734477) (lf 3489988619) (lf 13758734477) (lf 13758734477)) (node (lf 62126769446959) (lf 119852807651368) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 8855401031261475225664) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 7674755343157132083220) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 136348770959412) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 7527109346167288709164) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 9371981940512506298464) (lf 15101272279) (lf 15101272279)) (node (lf 3514795) (lf 7674611236765148987428) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 1035947767908483083) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 918839882200645684) (lf 13758931139) (lf 13758931139)) (node (lf 15101206689) (lf 1103489671851704356) (lf 15101206689) (lf 15101206689)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1144026463994478616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 9371900854828492554298) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 7010501415318493364236) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 837764097751072812) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1116994970222805032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 9150620994035402981440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 6494019608349008805910) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346069) (lf 1008908577555300363) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405471) (lf 9150449846254446313516) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853147) (lf 1103496267310956556) (lf 14832853147) (lf 14832853147)) (node (lf 3244303) (lf 8781505953182282924068) (lf 3244303) (lf 3244303))) (node (node (lf 15101075617) (lf 1117018060974129252) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 1080976068271767604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 1103478677137915946) (lf 15504007331) (lf 15504007331)) (lf 3162439))) (node (node (node (lf 882795696851353733) (lf 3408255) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739125901) (lf 1144034160575987736) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958095) (lf 8855446063959214129210) (lf 1958095) (lf 1958095)) (node (lf 17114734831) (lf 5903633724897170210836) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 1116987274648551468) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 1026937269984591912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788998) (lf 9150548947436481200212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089207) (lf 936849887898239002) (lf 2089207) (lf 2089207))) (node (node (lf 14698143899) (lf 981890281211904064) (lf 14698143899) (lf 14698143899)) (node (lf 4362592305) (lf 8412679162496524402732) (lf 4362592305) (lf 4362592305)) (node (lf 1810637) (lf 1103478675795738646) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 94561490010136) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 1117010363385823284) (lf 1630405) (lf 1630405)) (node (lf 9003074083391570215076) (lf 134703463465030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601))) (node (node (node (lf 1155211) (lf 112159246352408) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 837764092583575592) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 8486421113790339317824) (lf 15101206733) (lf 15101206733)) (node (lf 202317723713616) (lf 7674584206371291693076) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403094675) (lf 117653515960331) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270054) (lf 1144039658134208552) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 9371927891819419615318) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 891813892027105312) (lf 2089087) (lf 2089087))) (node (node (lf 87971266199692) (lf 1144026463994478603) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 9371972904725949218860) (lf 13356277955) (lf 13356277955)) (node (lf 17114521759) (lf 1103472079396962336) (lf 17114521759) (lf 17114521759)) (node (lf 3424553) (lf 936853188446388286) (lf 3424553) (lf 3424553))) (node (node (lf 1026915284114751620) (lf 119852807651352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 1144039658134208564) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 1103512763877933126) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 963875879145439256) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8265060181606887161914) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 112159246352424) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 131948911951912) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7674566193072293806102) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 864793387331960843) (lf 47830836387863) (lf 47830836387863)) (node (lf 483373) (lf 8412553061706957799468) (lf 483373) (lf 483373)) (node (lf 136904298930389) (lf 9372063008604333998182) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 7305703376888051138596) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 1117012563684425818) (lf 1302679) (lf 1302679)) (node (lf 125907840311491) (lf 1008911876090232884) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (lf 3211583))) (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 1035944469373550616) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8486466146488078221370) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 8781388846397831544844) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 918828887084204043) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 963875879145439272) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237781) (lf 8486457149184428113996) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1035930175722176523) (lf 2214797333) (lf 2214797333)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 14698504347) (lf 1103472078591655956) (lf 14698504347) (lf 14698504347)) (node (lf 3178773) (lf 8781541981979301953572) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850871362) (lf 981901273039798324) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 55531981545509) (lf 1103492970789290026) (lf 55531981545509) (lf 55531981545509)) (lf 3293511))) (node (node (node (lf 2751668229) (lf 9060024331) (lf 2751668229) (lf 2751668229)) (node (lf 130303739076749) (lf 1117015860944044056) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 8855464078357723643962) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 828744804740546580) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456909) (lf 102263641554996) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 981902372551442472) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 8486511196778003169364) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1026926274868150283) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 8265123224305089069100) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101288607) (lf 1103490770423824406) (lf 15101288607) (lf 15101288607)) (node (lf 3211553) (lf 7674728331454972461094) (lf 3211553) (lf 3211553))) (node (node (lf 55528088969251) (lf 963864884028997656) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564335813) (lf 1035947767908483124) (lf 14564335813) (lf 14564335813)) (node (lf 13208400242012121219110) (lf 134706147819630) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375445))) (node (node (node (lf 1155085) (lf 117657073008664) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 981879282806915112) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 7896161332227578953792) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 7969741118750436147220) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 123151745187851) (lf 12013723795) (lf 12013723795)) (node (lf 1107989973884518550) (lf 864785690750517292) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769431) (lf 8855464093750886432854) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244632126) (lf 7674701306558673305632) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 120957017686156) (lf 1026937272333533268) (lf 120957017686156) (lf 120957017686156)) (node (lf 13624729795) (lf 9372026947921477763116) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465285836958) (lf 134702523744288) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3244331) (lf 972891881070067792) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 131948911951896) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1117024657037197364) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 1103500669920936016) (lf 135805189808295) (lf 135805189808295)) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 1324114368627277863) (lf 954865381221548056) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 42336231399437) (lf 7896071256936496496698) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 5903624713299868942348) (lf 2040039) (lf 2040039))) (node (node (lf 112709673787525) (lf 126450682494987) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 8855392024062220468288) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7969786154746709934100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 126452897726516) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1008900880973856812) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 9371954915616207143002) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 7453232293481722200100) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1144030862645379156) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 981886979388424244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769360) (lf 1103500666699710496) (lf 193520556769360) (lf 193520556769360)) (lf 3440941))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 1080969471201902616) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 7896161328929044070458) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757540335786) (lf 828744804203675660) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1187979) (lf 125353654517800) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 954865381221548072) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 8412724209487914467392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 828752501456273430) (lf 2007219) (lf 2007219))) (node (node (lf 1252047977422446610) (lf 954865381221548043) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 69823350956091) (lf 7822284272944942678060) (lf 69823350956091) (lf 69823350956091)) (node (lf 190221619183690) (lf 1103472078054785036) (lf 190221619183690) (lf 190221619183690)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884619280) (lf 1080987064931844192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369674949) (lf 1144019866924613684) (lf 15369674949) (lf 15369674949)) (node (lf 6913024035) (lf 1103486373450989606) (lf 6913024035) (lf 6913024035)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 1026938369496236056) (lf 3020201997) (lf 3020201997)) (node (lf 1712335) (lf 8412697184591615311930) (lf 1712335) (lf 1712335)) (node (lf 69826572574767) (lf 7969759128750899150860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139277) (lf 981879282806915083) (lf 139277) (lf 139277)) (node (lf 1466531) (lf 1144019866924613672) (lf 1466531) (lf 1466531)) (node (lf 9002984002601856041108) (lf 9371972922318135263308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 8781587010278994346006) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1144016568994218042) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 8265096202707324796972) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1103490770289606676) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 116553870016536) (lf 11476967587) (lf 11476967587)) (node (lf 14430036163) (lf 1117009263874179124) (lf 14430036163) (lf 14430036163)) (node (lf 195719848296484) (lf 1103490772168654896) (lf 195719848296484) (lf 195719848296484)) (lf 3342667))) (node (node (node (lf 145138219417604) (lf 94560952975371) (lf 145138219417604) (lf 145138219417604)) (node (lf 1062946280693858444) (lf 1144039658134208536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 9150666026733141884986) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114718415) (lf 7674566191972782178324) (lf 17114718415) (lf 17114718415))) (node (node (lf 936845490254913676) (lf 105562444922932) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577405079) (lf 1026940568519524392) (lf 16577405079) (lf 16577405079)) (node (lf 14430134471) (lf 8855464092651374805076) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 7969732118148251156512) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094669) (lf 1116998269764829248) (lf 10403094669) (lf 10403094669)) (node (lf 106115624272032) (lf 9371927868729675431980) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114603679) (lf 1103472078994309146) (lf 17114603679) (lf 17114603679)) (node (lf 3309861) (lf 7969930282029413957674) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 1116987273641295896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1035951066443415604) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1103490773510832196) (lf 16040911047) (lf 16040911047)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1026922976333217816) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 8486367067296275890234) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040049) (lf 6493920523659648335884) (lf 2040049) (lf 2040049))) (node (node (lf 11610988677) (lf 139647037456408) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 112155286732840) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 8265105220901695832128) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 7453367392674450538516) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182836929063844724740) (lf 131950724382772) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466155454634) (lf 1116987273641361452) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509781) (lf 8855464099248444571744) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1035945568885194763) (lf 10805829783) (lf 10805829783)) (node (lf 11953868503918561476612) (lf 1080966172666970164) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101305041) (lf 1103478676735262756) (lf 15101305041) (lf 15101305041)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 981896874993221656) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 8486457139288823463994) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 828750301761896460) (lf 1941709) (lf 1941709))) (node (node (lf 1695889) (lf 94567060111404) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 1026922976333217832) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 9150611986836148224064) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 981886979388424203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11732696719070832476190) (lf 8412580083304722071596) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558295504352788506) (lf 1103486371706159116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 7305766427282834440228) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454623) (lf 1144037459715145824) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1008918473160097844) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1103496269055787046) (lf 15369789603) (lf 15369789603)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1026940568519524376) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 9371927876426256826426) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332299202606) (lf 882806691430170636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 270353) (lf 1026915279751708683) (lf 270353) (lf 270353)) (node (lf 3557187605) (lf 963886874261880872) (lf 3557187605) (lf 3557187605)) (node (lf 65426915254343) (lf 8265105231896812109908) (lf 65426915254343) (lf 65426915254343)) (node (lf 2040055) (lf 7674611231267590848538) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501148682) (lf 954868683447631936) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 9150539918246993887276) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 1103469879702585366) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 855785095410728998) (lf 3424537) (lf 3424537))) (node (node (lf 12013854883) (lf 131948911853592) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1026938369496236084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 1103512762401538096) (lf 15906676933) (lf 15906676933)) (lf 3457357))) (node (node (node (lf 221195) (lf 102258473893899) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1144046255204073496) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 7896125303430559924288) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762097385646) (lf 6493992585651732906004) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 116557292929076) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1035953265466703912) (lf 12819161239) (lf 12819161239)) (node (lf 14430036119) (lf 9372062998708729348180) (lf 14430036119) (lf 14430036119)) (node (lf 2007261) (lf 7674593220167616217120) (lf 2007261) (lf 2007261))) (node (node (lf 14832378005) (lf 981896874993221643) (lf 14832378005) (lf 14832378005)) (node (lf 4765294659) (lf 8486529189186280128556) (lf 4765294659) (lf 4765294659)) (node (lf 17114554575) (lf 1103486372645683226) (lf 17114554575) (lf 17114554575)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 112155286732824) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 1035953265466703924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 1103512763743715396) (lf 15503777959) (lf 15503777959)) (lf 3342681)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 3288670247) (lf 1144016568389681176) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323595) (lf 7822338323837052616762) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906463915) (lf 7305577262904345001996) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046280383705464964) (lf 102263641554984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 123151745187880) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 9150548936441364922432) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7969930269934786052116) (lf 974899) (lf 974899))) (node (node (lf 116558232961156) (lf 139647037456436) (lf 116558232961156) (lf 116558232961156)) (node (lf 855786745484361882) (lf 7822257251347178405932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1080983766665396314) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 954868679756480564) (lf 14295802051) (lf 14295802051)) (node (lf 123709890896033) (lf 1103490771363348516) (lf 123709890896033) (lf 123709890896033)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 963886874261880856) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8043744288718243676218) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 7305649320498383061004) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 837764092583575563) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880044) (lf 1144016568389681192) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531272257522401300) (lf 9150666030031676768320) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 828759098526138390) (lf 2040053) (lf 2040053))) (node (node (lf 2214797335) (lf 1008908580441292858) (lf 2214797335) (lf 2214797335)) (node (lf 140200686117051) (lf 9371810775139363586092) (lf 140200686117051) (lf 140200686117051)) (node (lf 121510733439179) (lf 1103500665357533196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260687) (lf 7674728330355460833316) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454609) (lf 1080990361923141643) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 1117004865827602484) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 134702523826218) (lf 1859779) (lf 1859779)) (lf 3211591))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1026943867054456856) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 6051207677487115059220) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 12819308723) (lf 1080980466318344232) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419557713788950) (lf 9371909876321398472788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 7674701303260138422298) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1008911878707740736) (lf 12550627475) (lf 12550627475)) (node (lf 4362592289) (lf 8486466138791496826924) (lf 4362592289) (lf 4362592289)) (node (lf 15101288663) (lf 134702523662358) (lf 15101288663) (lf 15101288663)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 837764092583575576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335815) (lf 1144031961552699444) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 134703731900490) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1269899) (lf 116557292929048) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 864785690750451752) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 8855355995265201438784) (lf 16174948557) (lf 16174948557)) (node (lf 202317723713584) (lf 6494001592850987663380) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013707411) (lf 119852807651339) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 1144046255204073512) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348821) (lf 8412724221582542372950) (lf 53332287348821) (lf 53332287348821)) (node (lf 210015244697710) (lf 936849888300892192) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 120957017735316) (lf 963886877550231636) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 8855473077860397006892) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465285902542) (lf 1103473178908606496) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3457321) (lf 909834889216999492) (lf 3457321) (lf 3457321))) (node (node (lf 125355399856260) (lf 123151745187864) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698520779) (lf 1080990361923141684) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 1103496271471706186) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 981890277923356696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 8412634134196832010298) (lf 121509793849485) (lf 121509793849485)) (node (lf 15235375275) (lf 8781316788803793485836) (lf 15235375275) (lf 15235375275))) (node (node (lf 253963) (lf 116557292929064) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 136347495333928) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 8486484164185122619456) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 7969714098252183502870) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1252017190694215698) (lf 864793392365174842) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 532533) (lf 8855274919476792344620) (lf 532533) (lf 532533)) (node (lf 16711885013) (lf 9372063014101892137072) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681))) (node (node (lf 1564831) (lf 1026943869403299936) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 1026926274868150324) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1103512761596231716) (lf 6913040483) (lf 6913040483)) (lf 3244351))) (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 1080980466318344216) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8855401027962940342330) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 918828891312324652) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 981890277923356712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 8855392030659290234956) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 936849887629803542) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233365) (lf 1080966172666970123) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117039) (lf 9150503889449974857772) (lf 140200686117039) (lf 140200686117039)) (node (lf 120410684874907) (lf 1103473178103300116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 8781559996377811468324) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 94560953106456) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387742274) (lf 1008922871206674484) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 195719848542276) (lf 1103512761998884906) (lf 195719848542276) (lf 195719848542276)) (lf 3342663))) (node (node (node (lf 2751668241) (lf 126452897726475) (lf 2751668241) (lf 2751668241)) (node (lf 792728653582860428) (lf 1144037459110920216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395921) (lf 9150611983537613340730) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 7674521155976508391444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026940557) (lf 102258474123275) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 1008923970718318632) (lf 12819308695) (lf 12819308695)) (node (lf 14564384967) (lf 8855446078252865290324) (lf 14564384967) (lf 14564384967)) (node (lf 206716307161176) (lf 828752502127362080) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043618172539877081226) (lf 1035933476472012864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 8412697176895033917484) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101255887) (lf 1103492969447112726) (lf 15101255887) (lf 15101255887)) (node (lf 3244321) (lf 7969930279830390702118) (lf 3244321) (lf 3244321))) (node (node (lf 29140078370853) (lf 1008900880973791256) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712325) (lf 1080983764853276724) (lf 1712325) (lf 1712325)) (node (lf 16040911075) (lf 1103489673596534846) (lf 16040911075) (lf 16040911075)) (lf 3391829))) (node (node (node (lf 9887652990688889487364) (lf 123154362794008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1008900880973791272) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 8043735284817523802176) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 6494019607249497178132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 123154631229492) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 918828887084269612) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348761) (lf 9371981935014948159574) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783983) (lf 7969885240535582031904) (lf 17114783983) (lf 17114783983))) (node (node (lf 1302559) (lf 1035944469373550603) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 864793387331960884) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465017401502) (lf 1103486373048336416) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3309867) (lf 7969930293024530235454) (lf 3309867) (lf 3309867))) (node (node (lf 56627600613411) (lf 136347495333912) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043708269824413548682) (lf 1144046255204073524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 1103512764549021776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p38073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc01a510d8c721bca885c26f01aa0d6414f50878312421a7dac5951f690f3e02d83cea213064c2c051078afa15fc882c49d0a81407631882628f471fec3d147c78f4e1f1a3a8c84b0ea11cb613680cb203a08f4396510380da032c121804300fd44060758131023d43fe01883b4a1fb01dc0cc90eea1f7078c7cc50f9831e030a87bc033076943d60e281f6a1e70f34279477b8ef6089239bc4510bfd029639b80a4a1e314542cd444581ca111406150ef81ca43b622380c28e231c4404150eb8902166a874c67308c9439e1ac81a4a1cb0d4c0dc50e380e2415a870c7b50e311c3e039870f217d41ee83d81a8a1bf0dcc1f750dd84e6407286dc7b70f8721343e1504580f209fc0614731814a1cc4425871900ca001441b42b18562030a3dcc0a5208a048239ac0a50e621cd4425883b0e321ee486cc06321af001c1dd50d580b20a0406150d380d2434682d81a8a18f062403790c6a19f160c23350cd83ce432e18f829ea193111c2c050c781de415a862c4790185430e05782bca18300e40414fc3842e0a947e1901ca17f10dc1b983bca17b0294398884b0fa6119239dc73b014942ee09b8120a1731c743eb507d826e41f285bc731014942d6052873110961c64032483783f6080a3b8c84f106e1a7a396c07f0e5a1dc2859c68f057942c60678068a15f085401e8060a15b1c743c750aba03601a2854c137019e085c136902ca14f00fc031504986b20a92816d0490ff61dc4100800f000a40b2824c7210e9641223d0c8210f41429634782b8a1471d1c3aa5033802a029481987088eff1fec3bf50a180ae0674270812e8f6320ec3d8509f838e098a84ec6851f551efe3d387be8e231c4405242518096094484dc1c703e11cce39980a4a1330c1c81ac0a5206a052a84bc03b019e018c39f810ea12b416c0d2509386ba0bf2848c2dd06d1423e509831b13f9423618d8c5c8edf013c3b7508b818e01fc03190898e3a1ca2843c0ef023d087e183821ea10b123c258508380e2087a840d07320ff086c3bb8844a0fb033c0c181a5023e41ee3a3875ea0f31ba418050778fb61e9c39750758efe1cb63fd872c8eef20bc3bb4715891e141c38a4fcb9f961622839c6bf0dc11fce42787f2a0e31624837cfcb0dc5210642188408e731ce405247eb8fd6201c42d47df909e1f7a836c1b506d141ae36386fa90a3214c42890068e7f1cfc426871aa0d31124061506788aa15f23b7c1c503e1192639b876f014a1924104506584421dee05290330ef51de64258778a0c70c6c58850618b2213ca82fc19f018541760e085d904111db641d876ca0b71d7c38ec83b0e39416609b81a4a0af029482281268e4f2134393503f9f162022811c5c10d3e408c4044769909a1dea388c73110961c92387c7bf014a1c4439d47078ed21dc4383870f0e321ef481f50558e6a029281fd03f00c9414e05283bd0e6a414641d87b8a09f1dc43fd87bca09b0704101504b81de410a824c0610006047a820d04101491e3603f829f0e4e21343c6504780f6110c0615043a08602923a3c83b0e8d41163a3883b0e69410e39b85eb023d410639c82a30f231c3c3c8503f800e0ef281ec04b03e11d0e4258742a077018480dc0a520361c623abc8210ead40a68148768a073061c08f503790961da23a9c84d0ea51ed642587b4a06b1d4c819c84d0e6540c63ad81a6a05f02ac15a47498e9220843b7502d823e0184815c7432053212c38c50278eba4096426873ea047214c41a50218e1e1dc280fc0d7034907ee3b880a50e1e1ce20f9c1f3003a07ea0afc07702bd40760e0820082bf03ec0af501b90961cc280cc059051a0714108482d90b219dc389c7131059405e35f87170df1405600f803303e1404e03b815e9f1b1afc7c650118d7e403e27a86e2a01b1aec1d085510985402e0e781d10d691c5625987e50dc61c5442347178e2e2142804c08b0865401e35f86faa00b20fc3c9c84f0f251c5e38b883d0dc5400e060857ea0031b3c35b82ff0dd53ffe35f86e29ffb3eec01a4ffb8b1212344008ff98fc212ca7fbc29d16e13fd62c387df109e1ffa7f9c4910a513fc618f8b089fdf123c2594fed8a8e1bca3f0c8430fc13fae36587029fd31f743f8c8530fe13f9e07082b49fcb06d42cd48398d3e1fd442188388fcf214c3f34fe386d23f8615982ab01853f7e33e86f29fbb1a8c7ce4fdb851208d27ecc5510c720eb42144fd7871e00543d6884b0e093f56317854707ee10a27e9c6f70cea3f464288853104d3f3e36f8fcd8b0e3f2e420884310013f2624684b09f8f07240e383149f8b13bc27381049f4b0df47d24fc38ed2212c3c54fc188a2067427785788f37212c3cd4fbf8f7617ae41087488bc317842f586b49f7b02d405d80349f7707240e586b49f7311540614fb781f2129a7dac4471f67064c2bc4fb18a9a10ca7d7c63d0de53eb635b86cb0dd53eae070836305793ea623187b510961f4a7d3c2850cdd3e9603d844b07fd165e2cb86f28af7163c379441380f60ddc20945778af602fc2bb4fa383261654223857c8827104c22183fe9f4318f47cfc6a51f3b15543794f9b839a08d27ccc6e10b823e5e41f880b909e202a7cac63d1f2715343794f9188de120c0614f8f8d7e17fc31f8f8d8dc21be441e8f8b90a621427c4c6c30a021b8a7c3c499093600d27c2c4910a4d) (ReplayFast.packedGroup 6 0x48363ff8586a0df41bc2848886a0df41bc4bf82b113761afc42f806b00de01cc36f883f107a1fcc7c591f30a561bec4ca83250a8a044c08a8909063624f40ad8541241a0c42905c6db0d6947fe2958994a3e701bc039848b092e47ca837c2b113761afc281906f020e140c907899523fe482a907c06f00e6471c2478ff99ff21fd28ffd1ff0a92068428182b113761afc0ad817900921b8c08382b113761afc42f806b107e20f43ef8f8b09661bec24583250a820c4407b920d85960ff401a520b8a061622904c2b11ffe26ea903c3a3086548161448350a4071d943ea5201907e1b8a8ffd1c9127947f63ff88010fbe210425986950dc547ee0d1858ca3f30e242df51f7822a13222d6c5af0b5a00d28fac4570b0d477e28184b30962041c1c491d782fa10cc0d084570b190ac68ef89a30a9e475a154c2a9056147ce2968994a3e3197c06151ef836606b406151ed8c5a1bca8f5c06f00e6150c2a591e9932a471c4bf51e7855e0da28f2c22f0c454786039806d0a8a151c4bf897323b2103c8f089b6a3bf477c8ebd1d523ae1bcc353890906360c8c49e88d123c708bc18751d792120c6c18f91d6a3bf01bc039806d0aa615242aa91df12fe26544b989b7238e1fdc3e7840f23c30e3430589b0a3bf01bc03985530a9215544bf899512e6471c8ec91dd8f9e1fda8edc2af0d214766039806d23a1475e49e833712c1475631888d123a70c8c48451d188ba10328e7cff3239b1fd442086e2a397111c24380c2a3930c6c48451c7891e14b28e2c7bd20a2408482a800b0405470e03a80db0185470600d81f0a37f151c2a0514f834a453c03f432f860e0cba8dec04f03ed46ee39387b6a373034c06380d11c9546de1de91b5a1c201928d9c451031a139c29d81b30af143b60c980e321d946c635c81f6a35f16c431051ad8e721e8c19551ab8a9e05f28d4c03f077a469e8708062a34b0a0c1ae90b2a34718f4218458f815e16c489b45358a6a163c2be91a18af2467e3698702a33b01fc8a781a6a3370d640c29094a333174c1da83e10a8a13128cbc0cd008a1024041514b8c5a452a8cac18f06c206e2887c03d00c917de2dc910e8be317c42fb86b4a3271aec379519180ea05ea8c7c5530de546362aa809687031484180437f87020dfc35a518b8f7e0eea3bdc07104ea0c1c3bd5189a052080a892c25b2249461e2478526a30b1db410050af837a42bc8c1d0290401413e8278204a1670394859518188a20f3a79cc4511e7145fe02b819b018545f601c840922f7018c8bcd089010145de3178626a2eb18ac8b9c6550c4945c61428685057145be21d90bca1f3015c87c516d8d1a1bca8b5c2590de545a613b9054a2cf18d4379516586a20b1418a5163866a030a8b0c283033e43ba7dcc19f1f71457e337915d8b62189a8adc511092a40328acc58508c5455e1b783baa2ab195c06151538c6209928a8c7a70ee5453e393875ca29b004c1de514588aa45127dcc2911f71452e2d58626a09f413c1e051498e821ca28a3c62b0c4d45163809136a2871d440a651418e3a018a89fc409010144f62c281a6802b17ac00a46898d121bca89dc8070e761c643df90d700c944e635b86f2a063201c8185137852219ba89ac4af022144ce7e381f0a2630484851814ca25f0dd41e7512d804a07c2895c4cd0bae0f3a894c71d00c9437e06890dea24f0dbc1de5125884a025a891c63104c1448631786f2a0731d0c81c511f8ba607ca88ec0df0846025a88dc1710de544661bd83790d694406025825d084e025a874c061205640e286fc67308761192863c8050b0d430608b855302f142ee065804304861e32845d08b025d42de09b9038a15308dc88550978636043a845c6db05e90bee018812e85e70bcc35682faa093413c1de478d80da1e32396c06d0e591c4603687108c9309ec3244fc381b243a2387c43d0e1d214e1368fc2843f01c410f484f81a6118a426c26f2091212e03990de908709e4863483b81da425a41ac06d211520be0c19100888b016c2224825830642ea411c1832151208621c83bc903b01b4860414b80de052a041c06d010508860388220829b01bc0a6415180de054203fc06d00fd0fb603983ec829f01bc0a743eb80e60faa040c06d0101206e22e840a844b01c411243ef80e60fba111c0710445206642188188fd3210c3f4477590861dd23a7c8430e9d2036421880c8f97213c3e54785909e1e12385c83b0e151d0641d8740900f212c85b470590961c123e0c84b10391eae42587c08f531eac3d447998f561e623c4c7ab0f11201640388048ff3201c3fc47e5900e1f923e8c8070fa12056417881a8f9f20bc3e7480f905e203a34fc8530d3d1fee42988148f4f1e9c41247ef8f4e1fba3edc7a70fb51ece3d387b28fdb1fec41147678ff61d9a3d7c8210fd91d8641087608e1321343844765909a1eba386c84d0ec91a7e41a869e802b1c3400a470b8e160052384c70900291c163828014a12b033c84a5117860e062413a832aa07303bc81c5111830244427edc0791fb50ffe03d83fe812f01d404b421180b2084211ac07904693e6e03c8f9a898b1aec262412f80ae04ba2eac6b90ba9132e35d84ca898f1aec26344c38d76130a264c6bb09911bae35b86eaa22b1d7c0d251138286069a84ad09500c1444603780ed0295434e2c290d2a21f)) (q (ReplayFast.packedGroup 6 0x164108802b01854b4641f880b0b7d4b3e36086dea59b125490552cb8d360b52802d2cb101e1704349869b0dc2401416a52cb8f2a211416a86970dc14b260c8922ca58f078c16a87950f2e203c3f285c10d3212ca256c699095a1712962c8290cf54b0e378817902ee012404b52c187ee10c295fc5ab0452188a95ec63d012a098a95dc399075600d287fc01b21fd457603d807922b94a961498676a53720344155189a312019245cd2a5253622e295cc7e709ad390e1218e42a56f07842e3527d8a3249f295ad17106d5145e28b927ca54b0c749524015802a20ba959c4750b354ac67c586f8a2e718ac8b952af8fca12c2956c0750052006403b811702f518ce31986f2a557155421752a98c4e18a4315866ea54f18fc37c52a5863622ca951c075003201e401581f704c94a8628d84c2a53f01d403c82af25094a763788262a52b01d403b9294a5370c8c47050f38dae43ca94cc54b0a1e35ba94bc7ed0e714a562a781b502f14a4e2828feea51f01ec03b8545251d4a4624684fb0965430603a8029003201dc8608174a51f125c2a0528d8de205e2945c5df0d694a2603a801900f200ac3799287a3620992942c63704c54a0e05980a705794a0600c802b03ed45ce03d807922e549fe01c80632112207293ec6cd0dd549ee32a8690a4f30a1c0e68210a4ef40ac08f5275850249c20eac04d012d074e0e981d50d6949ce038826b0e7149c60e28210a4df10f41b983c321b7436c1f7526d86f2125430183b4a4d7164c2bf526981ca1222933c0e106c60ad2932c43f06e617641e152638bb20f02930c215037a079a92fc0d101a63c8292ec13b0249496e06e824d012d496636286f8a4af03840c880c2a4ab1a3c1b182b6a4a70384928c1930185493e13f824b249b071c11a485190a220f2925c48f0a5149262e38f970dc1491e91680c300ee0c52922c40508063852921c67724831c4c42251a7a34e0eea91fce1d0276380a91ec6290c5e0ffa3f7c7ef0e4548ee07180db1c3548e621c91b5078148de01c8405010148ce11e92328f031e9c3c05235809e045a919c07f20ea420a918c18701de052a917d08900fd44d60239134a45b01e414480c2a45718bc311473f895e1cfc031522981d603bc702473f8e7e0442212c425012e18dc24452278202404a912c0532447174c0fb522180a600d290fc5b3243b1b6435a521b84d606fc11c8220a3ff0c2c7ed42bf81ba025a15bc2bf015a0ada8f9c36702de1bca8f5c331058a0c3a8f4c555012a05f2835d06b06d547863208676a3ab26e48e4c7dd1f161bda591cb9306462c8a835d1610b353fee27b8ffa92ff25fc27b89b9064a1f7c1b387ff03421622811c59f0b8126e624684f7096526de3fd880892ff12344bf49b1901617024d1c59f20452656402885a92ff13dc83584b30fc2215a4b9c54b0de5221e2a584c28563475415847f78a9e44e2158c2b11346153c8f042b18fee26c4158860d13711fde8e4899500e601bc29587f70f9e26dc443897f00da47842aa898f12e526de315862f136e47644b951e1856244e44dc4887856226e435b8553110d474e24b900ca3930ac44dc85490d6e221a4ddc497098524f631586f29213115433748d181be1222443d1d311a2217e31886f28a5f037c04b43358a8a125c26242b1866a20fc158907313750cd6297862b0fe601bc039885f134647ac37986bb066a47a242fc52f0c56217c3f9806f00e614ac4ca91d311a21bcc037807112120c6c49e822f02b635aa42fc7f30f9601bc039885e8a5f1fcc3e5806f00e614bc8f589a310bf47848ff452f936e1fcc3e5885f00e614bc4d1888712fe47cc264838910360e844b94887910e26c43e5885f056226ec35f850323b21b7c8e98973108e2344317880512c20e248e449618fbe202c2df8699096114be44389b10f96217c039806d0a5e25cc4b0897f131f0e3420749618fe647cc28d84c48a5f221c4d887f31016217c158806f00e618bc4b0897f23e613241c485bf0b3a1a64297899507ee189c310828b0ab219ba4b0c7f300de01cc8e38995131e0e244b0498f80e61fcc03791c7132a155c4c784f923af12343ef84b0a0df18b48375011892e1322443c62d110e20fc3f99011134647ac837c6b90de54046443883f0f9640444b991d90c1626da808d06f071201cc443883f0fe601bc42f901112fe471c4ca862d0a06211c402854723a623448e4c09523ad41be0398887107e1fcc037885f202225fc8e389950c5a20f47c582b1137647248378972a42b151c04a815b02f541be35f85ab07ee41bc31051c9910e20fc3e5807300da103a808c06f00e647cc29589950a8a0e9c264500f8db60bda443c2b113761afc80788871346217c15889bb0d7e1b8c28184fd12fe263c1d384c7892a131a443c85f239240444439209874e132a808c2b1202226ea8e4c54b110f25fc4439208a0df18fc37b4d6f892a1312443c507110d258623a8fd4875b0eb42ea485fa3aa217c4ca906f1346041c03780730a9e242418f8961036a1bcc35d86b912fe26c48e3848f241e1fd427a87e10b3612d423a838d12e5217e8ea906f1346150c3798335a39224f442f806b00de01b4484831f06462584468921502b635bc69283350666156404480c2a43308bc18a52178b56188290ac3250a86056c18892138d4e1bca908c1b506cd) (q (ReplayFast.packedGroup 6 0x223c80b888aa5df040c977539f8b0a119a9cec1bd04f208029cdc24b2733174c0e381f4a72f16d401a539597e60c6c62f47178d7e1c5a9c9c37108060faa9b3c0c7245e0182782cf05042e4d9a9c8c44d0a7a15f29c7c62f0b6e0fd4310538d856a18dc15e538b81c206e415a82bd26ab153c9aa538980f6015c17882ed20161ad41c28034a70f007c1bb9304a70b08bc13053838d521a8c357900b27030a04108520388120114066843906de480c8ab87b720a21d943eb838f0a0a118a901c409008a033427d84ff071e480c231537f80de03bc0c39032a6fb13ec27f850119c14dee1b78439081201148cb87110e52047482883baa5a31b042cf92d10dc11a7e2cf869f0dc14c1e2ec9306a31b02a400b918ca6f315540be53778c721ae47c947178e2e1bda9bac76b04014dce2c893718a4a15e29b7c18301aa1ee28a7c0c9229d4db635586b305f94be697c86f2a6d70c7c0d253698a8e10ba9b3c2151e3944b600b912ca6cb01c40e08708a6c7032404051678a9a459a432c041019221929b0c6af09914d7e1218082a6bb2114372535b837a08029acc6c30dc54136139904ca15f0854857535790a241ca9aac6370de54d2e05c80a905794d1e01180170d76045a9a1c15b26154c5e36a9316a6830c6c4a0469f8d3e20f299ec7bb20a217ac82a800902414cd63e1876aa62709e481653118d7e1bda8dbc3f70c41452631e809508653bfe7e586e49de3151437949b3900a16224b8c0b7015206e499d48658102452408844d389a62192439d31b10e5134e26986e912e202dc0548023002e06e499d851f022d25f60098005236d22262aa916690ff167c2df4875855e0daa432c4d310ca115c05d80b710fe146430783e11112117443a8fd50af125c6269851909a61ba498888ab817602dc2bf48a98a3e134a452c7190f6a0eea450d1bb010122760fb88818c761bca269d00109a51b3608684b689a71b3443284d3017202a400b8025110221cc307860d057a22240fb9355053a4d1a440c0b7015206e400b80251d6608549a1935689a71b3c05b80a90372016c02b8023002e218499a8e9f1dfe04cc2698e69269a045a269c45700b6228c45084d307ca183c3068607071222ac45288a908ba167c44e85bf07422044957889e8d9b2204451886109fe4d2c36688a09103400443280b70152016400b80250d9e06e44b8860f1102078c30681f726263b6c778858510fd25c643488fb09fe1414479934d11dd220622b805b07ca18344cf89b308ba25c41d0897d0a0a2202989c1e3015202e415e8057042e3a9409d831f10e546a634586f29d431344750500d86de46a27a4c8e303c6256a782cf0504323d227d0c31f11dd221685682a090cb4d04054933d262602e4806887310c24d64307860d0c0e0af44448881110a0a7433d88291016408c10a80bb0152016c02c80571e923d2c756848909a221e427983211f42219299fc0bb016e016c02b857f267e15f29acc861017202a400b802526b2085410b935b1e823dcc0fb860905794d6e05c8017004a42cc30681f71e454d663069354a01b18349a080b7015206e499e9313002e00940fb8ef1201a4d5c10a932ca6af015c75581371dcd403699e80b7015206e47788017004a07dc05c80232696085480681170c1e0af49a8c217028239ba806d33d017602e405b80a9269a15e424b860f201a0af424482171e414d2e451934b09fe4d344504ef1802e00940fb80231d664d4c9a78117269a4d4427f88a311f6078c4cf4eb380b2015c75981371de14d56434886100b2005c01281f71102078c785535380b2015c09d81411cb14d3e02c8057269d4d4600b802503ee016402b8879114223cc4c581e3269f04ec750534d80b6015c24a84f2a697228c282889ea67b02ec05b86cd26794d2624b854507be130a9a3c2151e454d163b2838ea6830bfc9a053438c1a07da9a0d3130dd71b3c375533f893a13ca99ec6cb0afd4cee02b8e659cca04dc09e8e5c9ccb399499cc1331d354cde1048749024d4cd645181a311354c4e05b9313017614642bf533392d60c7c48b50c78df6431c42d53318a92056c0bb532f826e04f472f532d91360c7c44953138dd24c4a995c24b05694ca619b8368a64f21a4436c31b10d94c9618d89249203240445788cd83be078c4665323924a2374086886ca6431524379531f92664c7618d88faa6370c7c43453198636246a98bc05900ae0d1c16282fca627183c1f1931126254c5610b82151e314c4e02c8f57017202dc05481b9057a4c4c7b6821710c14c4e02b8ebf026e3bda988c05900ae0cf41794fed8c7a3fb2987c10d1371436638f87bb21b14c363838202a6170b1418853098a9205f2983c27b04054c1608b855309854c0e1de80a3040544a689487d6a6031ec43e252ff8b6218a297ec5ef24e14bee05f80af03714be631582b8a5ef107497ac37707fd4bce36a8702a5e309c40659054a5df14ec80952338ad6404a0a5c307047a4bbc0a58003001e48ca977c7590eae1dfc395821f000a01fa919c26b24654bb60c380ef024d4bae1af830ea5d30e1435a52e78152029c1bb805100694b9629e8fa4a5c709cc10452e18316049a94bd2970c994b7e18f8b8ea5bb186435a52db82f246ac96cc0f520254b5e3308702a5ab04bc17e4901a5aa22940ef8900a5ab07940f08892a5a7) (ReplayFast.packedGroup 6 0x52f635786ab29790ebe2a88091075e10caa60c2171ead2cc61918b3094fb079453e54bf858a4b32a5ec20d0bfd52ee358830ea973078455054b78dae1ad2a5ac1df15d552ce1628343061d52c62a2849700a6013c26454afa806401aa56c6b7058a1b3c35a54ab89222d0aa54c1e528fd476e31b91da9f9b3f347ff54a7858a0c5aa52c32116014abe9578810a94707940f18a76a013155480453f7871a4fdaa50c16b04c95116a2286de964b0c7c592549f8e2a2782a4ec7ed0f79526e18f8b2aa9332e841908b0aa9270c7ca49548da91a2e72a4bc38d12c152561918b5ea9270c8c59a5491863e0c8c595548f86422c3aa46c321160d522e5cd948986422c12a42d485290f0c7c1918b36a90b2c441908ba6a9070c7c5105481863e326aa3fc1df15a912de25b8810a8fb078c544547b86422e52a3cc6cf05fe0bd23fdc7fb107951de0f294758b3e1b047cc5473a7862a7aa38c50317cd51be0f08a90a8db0b1436c82f8a8d714fc35a5469863e2fcaa33c323165d519636086e0a8c7115c31f8690a5d30e0c9744cf789f2140c67b5461863e517e1918b26a8bb0b141988310a8b7122c25954598b7e3e5c7ff44b78fca12daa2bc6c319314fb622193eca8ab078c8115453871a3f22a28c1470a55513e162944d868a0c3aa25c2910d215126478831b124d511e36986b4a88b20fc3f98f84a8871b5c2ff51f78aa20ebc8fb5441863630a2a1fc31b182150f60da92daa877065c1a8520d8fe64832a1cc319170d50de04a94358a06477c372543386322e32a18cb8906322e72a17c31b186550b618f831b1815304e18d8c12982b0c6c60a542b863e50a618d8c08a84f0c6c6275425970e508e18c8b9aa8430c7c515541f863e3272a0ec31f1941506e0a381788e2b043438a5419863e322a652c31f1949328e18f8ca2a82f0c046c854158062007c08b51df8aaa20fc42387df100a477aa09c2a90d21504625a940f8fca2042a06c6d10bfd473635f8503239a461aa05d40127a74f4c42b54098d3a12ca7f4cf851fd226e2a03c83f0dc1501641f86e4a8070c940a38310a8031b1432086f6a7ff408c33b82130bb94ff607282bc9d1b3a343398e88a7f700d416693f989421ad29fbc48f238e3fa425853f592c220fa9f9c0d921794fc600f81f6a7df06341b453ed889e1a429f5c503096d4fa60f19004a7cf007408b53e5a046314a9f1c2ad04cd4f869f0831b063e30129f0cb8306322e5a9efc0bd03712e4e18c8b9290a3214437153dd8d4a1bca9edc7e5108e3ffa9ecc0b900694f5e0298432a7ab07bc2ea53d3908241ca9e8c64124b14f3e0c680c2a79b09fc15e53cb89fa28da9e4c3a508654f1e281850513fd4b6e2a792da829709bc0a5519980a646628cec0c923391dee0c4877aa1a7034c869478d81961e329cdc0d3273d4a1e3769286a1b3034c86c52f180da4bc2889c0cf2225475636391d4a473034c91c4535833214d2197c275065d1c3e069870e90a7034442953858c624e128cac0e123294d7e021935ea67304f499c52c18a8e4b02966c6bb2599109606f8424a4c300f493052638882498a89fc0cd227d495e1419256a4d7064c93550a581ca42929c9c04100fd45f6066917c843f09d410f484d81aa21329c8c43f07dd212e21e884aa0bb09dc82e483b827a20ea41ac03910694a862a592a0a707014c9cd5363886e4e4a977c19927214afe0209362a29315548a4509d850a427290bc631257d44960c7812e9f37037c892481d818e2072715c62d242d24360cc92ee91a7178c9c14895850e3e6a3e6c2490f9a18ac3188894919f176498648338d3214b2401c4550516030a3e7c45d0b0d1f361248631121a1bc4037807306360c8c45b8e2b0f921f3c3f888030a56231c0ad87cd1182125c2a0861723d51f36467883308021f349e388d308ba161c2828866a78f1bc40da859b02f2037c9614e2b919e18c4419807300da103c715838d118138ae039806d1066103422b840f0712476446986f100de01c428d859b099605b40b08e2b0c2e38a278fc31f06362472486c63111fb0c7c19188ba919f18c431688ce8f9b13d4419807300da0e3420787cd101a1f8425b84b105a612b2469c6310646232a44ac32311a520ce19186310c5e22f23c4c2c505e91e1e08692908f0b078c2e042498c562434124863111620a6444a47838a22130a124c2490c562432124c8950492244c318862d0f0a22c4481878703c2203481186070561092644a8f1f0f0618fc124478580da01c49e5478380da01c43188677116220a43c2862d27910926037807300da01c49e386310c5a18bc458890311d6078412487870f061e24420880d0fe220cc36f92b70b8219ec27a8389071a1a6422e852d11e223f447b8497110d4f2e318862d11624f2648181e104914f1e35e86bf12320cf438153c5867a4bca78fc89500e601c431586310c5a0adc458890303e6078478786171e3d4f0e0f09022a78300bc00d81f68e6b1cd4000800d234d4efe403800d07754ef61ff914aa47b48f431153bb8cf6490437253b981a24c329dbc6b305f14ed68158062a7670d8c9c553b186de0efa9d7c23922154c364be930ca75b11540cf87010af94b8e0e092e2a7570c6c18c89eca753152c2624d1d8d921b0c3638d1ca74f1b6c27782f8a6cf00e49b353a58b8e4e8e94d8676a743)))) (q (q (ReplayFast.packedGroup 6 0x8f478b5629abe2482ab13d1052c4b111c2bf520b893a482ab0fc0c12c3d588e13f82850c4558860ca812ea05f02f4817561f815e0ad289fc045227d58760cb9012a38300bc8e0561b86ee00d2afac31d1609418e19195f49d3f0c748314e6986363132730ce9f1cd204dc730561981d60482b0bc2af04cd58562818a069d3f04cc09e8e9eac270c74583561187060ffa60ac2f905ea066c0974b93982a0c7c5c955838156560ab07c28d04215836a868540ac170c7c5c45609860e270a845d08b05e5581e36c95f10d69578601d8062a62b578498a8f02ac0b2e5cb01c31b180958065df95ff863630aaafec2f92bf703fc35a55f9815a02ac1a855f7846e52129fcc6db27f157c616395f0ab73016405c95b8a23b013488e44e589ca137626e86b4abeb0c6c58d55f381d641f2af0c2192bc157c61648034abdf0a3c10855ed8d2a12c2ae5d5cb29d5565e0cd83509a033404acb55c1ab820c7c98c55eb8db6128416486b4abd3154c7c3803502261312ad7d5af06320c7c54555afab5e2a32a17d42f178d5776aee8c34abcf31ac18d8c00abcb025495555e39456043464555e1a62a3d1aaefc051022d304e609831f06322e42609cc131749577618d8bc8abb715240aa8540982b30545d355d98d9e5742aebc0f701f21ad2aeac6312271574e0868ffaa40f155490355d185920bd2ae7c1930afd57360c88350ab97064c0bb55c98aaa468aae3c30105e957160dc8174ab870c6c44b55c191ba0c6447155bf86322e3aadec31b18393b4e1838ed29ef31ba47bc55bb83821deaadcc057016e0d4417955b7811205e296dd1ef0186022496d55078602541aadac6c119fd544637090732a2156ce14282bcab630c6c63355af86362a8a562c31f1589009e2d58631045e188cad5802702b60c4c1488701033e4592013c6b90b5618c411786230c4e113ca6383ff0706009aad6c6b910bd4f4e35c95a4a26f4f4c9884027804e08bc31882c52992513c90f830f068644dc92386850112098aa10d421140156ae11791eaab5318c47ce51638d724c82199c33322c5569e0a98312ab4b18c4ad1c54f0de5568604482ad04c5565eacb8c889a03340427c8d010a0e2872acfc017004e016c1da83e4ab3b09fc15c559ba07e1bdaaa2d545165556662808a3e9a0331f42808a1a99db33b453684fb1a01565e64b84fb1451105e20b86f2ab2b153c0da958aab27056c2a0559184864d9aac7c30105e555362cd856523dd53fea7f954cab1b123c2468c8ca5671454959558b8a2a43aa878c1b50a9e43c2a37d46f160156265bd832317f91fae36387eb0ded561e3e187d4ab0b0c8c5425583815e1602ac0c34b02a60c42abfc3490cbe1c0aa55c48f2955539e1a494e7061d11ae23e846b018555f627e8cd0a72f3f841b545b38b664e5aabdc15b062155e62808a5e8fd71fac26b4a77863e0c8c53b5577a39e2d6aabac48f295f20fc41e87f31f1652bc2945573a39e2f5a428c6bf10a14d769ae85c0968713f42818b42a5734ae441e557199462f828e7c4fd239d35be2888d6eaadf2a841918a88aadb01f4207556b88ee55a631a8432a6bb203c9ae556786462efaab2c323178d558e28384f914895586a6d80c2a5634ac441354cfaa9215e2a46d4cf291951f60f2947c94fb078c53e555f828e05daa4ad49517b555765ba832317e952e6a3e8323297151f6a3e8b10aab713dca2954d9a9b22f7aaacc6950a51555e14e867693a71e144e954ff863e53faaa6d54d174555561918b9aaaa70c7c5fa555183c22702aa7c31f195955361918b32aa974a6c33d554988aa3faaaa3c44d0af1431623490c4a8cf00cc2534ff19fe2519c5cf5545863e2c12a48d4912915550ea2f8b969fe30c847f8554186fe0f3aa9fc38d210a54f6a0785c6aa772d7c1908c9caa7305dc0bc95378092045aa9ac0af0afd473e36191cea343030414591a0aa670a749dd5531817e1222a97c29b05322afaa96c2990ced54ae24f86b4aa53117414c93baaa4f0f9c8e35525803a00bc08b55238fea1f848424831900a20c2a90c04d02f5547e16e830e902b211440a85dca99b051ca66551d821a4a4aa8dc50513cd546638287ad0721545e0a981651fc5543e0bb817b01b6025aa49c4e90d69487635c85a924390e761ce85d4a91f524ca475461a8c2543a671cce30a12290aa8ac2992485544e165830eaa231b045fd550f96020c845cb43f1888e0fc4214550d889a15fa010c077004253e2a85d4ef061d54260719008aa0f04bc179520da41a3fcaa3dd47b15fd541658183211731540e546832114e55406a7e89f70a022f32a7fcb0d06422e8aa7ec50909fa27caa7dc27f01ba0ae2a7cc311062601e4a7754f780ee01e418954f588aa3ecaa79c0a7016206e486054f1815e15e2a77c2cb059a00d28c8c077232153b606080af057153ae0bb817b29d3036c0dc54e785161c0aa72c4550e05538e0608578a9c30c3c30d86b4a9bf044481381a68c671ae43194783892a154c3c154dd892a1e0aa6dc1b106d153661918b62a5ab0cc416292d4a487490c83954d7892a144c26154d58c8219d2a69c4fd0e2d53467dd81f0a99f0c8c18f8b2c8a5b051c29654cd834205daa65c2c5068e0c42a64c2c5068e0c3aa63c6b90c723e72a62c1e503c629faa47d48f174916d636c85b50d69530e0f281e3150d) (q (ReplayFast.packedGroup 6 0x590637786a5016a59042bc56eb8db20bf2b74c3cd28855b9e31896e18b62188ab6dc22f046607d28c7c3e7235d3e0635d918e93bf27dc33085b12dc2188c19189df045e5b6a7bccf791f015b964b0920085d31ad417485feadc31b4433086310e06277cb70831d14195b8619b96e0adc708ac18a56e186422882b6fc66127895b764fb96db86362832b1fd63f0069593e22a964eadb3115422691ae9c8f066472356d78d72446c213863b03a95b5689c83009e8700e485a4f3d94f60a745a64f3b9e863cf421d8f3a9e8710e42208f42ada70d6413790baada307148de4ef18d763bc27e7c6c31f9d537e075818329bd59de2a99676a6030dc41f6930107215b3e025852e95f72c7457d81e314e95b3694c854b0a1e5b2e02884c2a8d751ac18a4f618b623d82866c76b0eda1c343c790ccad93154c26456c78c821b147e956c58ca646bab61c079051641a2b60c6ef02ed233e22088cead7f031c03256bd830a035c39d55599f161fc4aac86f6ad772bcc54f81e5150d5ae60ef81e117e526864d0867aad3f00f4b4f56b7807a018a760c143026e3b0275dc143026e3aea492c14312495ad610882e520155ace01c807ead6303bc09056af9f7646f28c9c54b23255ab6077814c83a7074c11a56ab889a14f497a56a98a4a5a9e22692f4ad4b060c09b931ead470734b50c5e904215a7e10c8060ad3b1d840d4569b86e610f41de56998072018ab4bc07100de38a283dc18320f6047ab4ac7b30e5d5a4e31887f6a27b035c89e569185020af2b10c0fb2c41112e225837d079d20de0068013106d5a3e32093d1053a20b2b46c28521863e9aa4ed49d0c9924a63168928ad1718dc13051bf87ee46fab44c6450ded5a1e3ef8786a1ef0344442806483f3014c87b81f8ad0b10dc23253db891a13e49ed84b2ad07152489c56818ad659fe22683feacfb59f44ef850313b5546e5a7951b16d559f62848507168d59ee3179138acf319d494d85beacef3e1c26153eda7da195c310505f88fe417a81fd3d1207e408ab3ac4770c6a0aa495e9149012a0e9413381c7006959ce0298e4c91a3106446853b984da4ee2b38c80b0fbe171c16984b4ac7318bc7ce55c1807603b4067814d2c72018a993c2d905ca55028bdc43909a2455a755c079050e030a72dc43d06e60eea4a0c40722f51cfe01d873e927304f409b8e5a925316ac31148f38caa188a269c4d311e622ac98b8928924b04dc75548dd81a20192269c8ab09a622d698b95c089a702dc05d85791156134c920805900ae4c5c19e82fd0d4e22d446e8549127122d64519317264e490402c8057067a0bf4359831b12823e2441f87df0a924c3c45a892492731bcc18e8631115d22d635d805900ae4c5c19e894105fa225c7c482c1107e202c3c986f32ce2132408382d50646078c45a863b127159c61c483a71272078c2e35319a62e4c62b37c23700fd59b638f8062acd70c9417956698b624792b33c2790655598e18f8910acc303ac24984d6acbb11040de965aa7ff0f9c310498ba5a2262a494c31b1251251e18d8946a69b18fc38b531f819e069482dd05b00c5490636d80bb016e1b542bf50718a0641c24d7c1d9204526a6288934c934f19dc4d0d2410dc1267e02c805711f71ac435482f891930f8426448a39146232447d860f1351255e0ec8f9892670b148f148fb9192182c4cf88fb1342167c360965c91f71814464c8fb263e180c4d38025002e07dc9ff89a912ae18fc33089af2a2a490c464831b05264e1449953ff8c0e4c7e4ab80bb017219bc98b931e92af255cb30531d8b3e215442b88591016206438993fe92af255c4d3966313424c749e289aea63b1b04370883d1f1619049e883252a2a4c74b3353618c764d842ea5667919224ccb32d1e5045e52ea8f2c63123c9255e4ab966380b2016c2d886d90bfd255e4d389571342134c4d486c10dc220f47c59401135e4c5c18c8932acc3134c4d4565f8b761842b2ed0fb11f557262fd95eea1b310e486c4535888e14d2197c189065d469e09891a69ec318ac7b05593812a57229c9c5492b250eb631c83aca6bf032c9af52c18c5e4b029c3c0c9272526ee2a289baa6a303cc892438387064e1a8a0c135228110b610a9350885710b4378842aacb717648249306a34f060cb0c4825826e43642f588250022000c8d35659855a0a9c06156579016171ab2ac6d10cda1c0ab29c63f0ce941a60719068a3e306dc1a0465d8cba47c2b28c3410e060d9c1b2964f850a494a1a0c341067e030ab26c33f0e060a14836564b836e0da2b24ce8b02663b029f1c08927c5591e026805102e95916b1182b8ac8701d403d8430ac8301dc03d8540ac7f57c49fc55c580ee01d405380b12b8958f635586ad020958ee3aa874725d9008603b8079016202cc8b280208297032c0a556338a9258ca9ecc0b327b158e63a9871a8bf317e435a5637836a46aab1ac19f06a158ce2a085690332030ab18c0ad27bd58be0c69012ab6b05f40bc80f52469127e01a815729f10e1e24f8386aa571b6ca954d1d9a3a56d2b16cbbf210a2f62a91d523230d58ae32c96230d21586e18c8afa9ecb0c6c612439f873e12642644f618ca6188a78bc1912bf206e2788c07700f20c52721cf611c863c42726c07b2c35391e0cf83109c7738ec7b28e4d047e3c8a71dce3b0472090c7234e3b9c76) (ReplayFast.packedGroup 6 0x382c2ec82130c9a4544101574986e638641b78e15001a0db4138867301b210e439d8739217a1e9c3bf84010c9a175c2ec8e0b2d4e14e48cc8e0924365d1e93c8e0ca09311042ec9048ae8b408482e5049a0924172ba1c5d906de11041e157418636420a851d2ed214648c2945c5e525154b0e31a92c2ae7f141c2848cdaae7b2c4c18e832116fd416627384ed20153a6e77c813b1d35395609d814102863952712c0cf20b13886710823f04723892710ce21047a3a92a8dd67d2a355cee2aa843296270c7c191831b162510a62aa8428ae734eacb9bca03063e27aa78dd2451d213c4e7898e95080e386a789c40908063862787cf1b1e1e09bc7894f1b84d609d478d512981a644a4b425733826e0492ae4c4532b9143d635c90f4ab9357242fd8033079d4e7e21c939eae531a8435382f8abc701c4af15721ae420934b945721ae66034c31b9721007a1adc157823706025cac03f87290e3a019410a8da52e6b1814b8c57338d6e0abc180868f1bb15cc6560831f15315cbe02983b4a4ff031c93f572b8d6e0c046965721ae565c82b96c6b70602375ab95c24b2e531a8c31b97278d0a188ab81c04d0d721aecb81572588065a143eac7d50f860fb2b91c7190ef20882b81c3772e055c8615794178d6e505ab42c4032d095c7e93c8622ae3b2a6c18d8ab0ae371adc1808d429a23034c23390b900c528de168855f8d6e1aec51b855f09ee13f45e3455f946e1adcb8d855e946f1ae435b8a370abe13e468881e315d928de35c86b70d7613dc27e8a36ae3713e45f55077a0ee1192b8cd27924ea0992b8bc0d32d6e429c6ca47b98f724cf400883baae2b12c47c586950ded3fe62478ff90a4d5c4eb3a80c2ae232a34a518ac08a67106c29996a6ae1f03cc08b570b86320c6c47354b7892a52da951c9950b15262631b92a292f701ec03c914692f325e427c8503131125e64bc84fd12f55c2622e858cadf3123427c84b2adeb146c87556d5874e5372904c54b0a364822b60c0791e2253dc19b86b11ec24aa2b3ac0b5016201ec03b9106abc709d48215561847e08f4737515d8c62457297fc07b00f24bfaa62c07500f24a12a5ad15f0c4952a62bf85430a81514603c8077068e529a954c0b5016601ec03c92a8a80f125428784f2a7ab0b1478852eb849a0a0c18a819701854a1e2d58031045e0b348f2914b062a113c0ae83fea42b01e403d914a9f2f18ec1d993d499d349e4469862293a31ae44e84a6594ca2f1a536cf97204529961c68bb694b31a9c0158079003201d478892871171294e29e8fb2949f034c0688dca947b366c3478d8e840b06f410a8204946f33a40f18ad894672a5c5f281e1160d276ea6294b516d1274612b81f2938f274435c86bb138e29ea4e8c6b90d7652a24e3c1e316910b460a082d092ef0784580455f8d721aec66d8ad303c62efa255c15b28b90b4635b82d114961adc4ff86bb148212ac25786b914ca27440f196f509ea041c377855f14ba25dc53685c710221f44191951b138e47a40be8a3300fa117420849c78d6e27fc35c8a6514ba27440f185c706362854408880510121fc437786ed0342162c22b845d14660254af2921502f60f9ca288a5292ef1adc08384f52dea1aec52084af095627fc2af86b914ca27440f1888b0c0a29a42cf85c310120c6c50a970f0326271c18092fb12ed271e35186ed138e113422a8620938f06c43538977018608c4975455f8d6e27fc35c8a6513a2078c44589c714da158c2af49c78d6e1ae453289ff0d7629042e39671063e0c8c40888291452279c3e89709036a58dc8f4970b00fa1044519455f8dde1bb42af89772daa3f840da859b06d20ce48e549778d721aec6e98d9103e64f0402981f7006659d41da42d18d6e1aec16889f1278e27cc4fb84ab0ac228042ab89f50d4e41cc9ab883f295e1fcc4f58879860a14a2168d6f509ea1a8435386bb0d4a293c16889c712ee28dc0f1832328ea276c18f831b147a286c50383cd09e6067443c8a430ae6539c19b89dfacb2558243cc6a3226e18fc8f242d1949e0b4425584af2dea501c526831b10f22822168c503095612bc52795e32d82297c4ef82d114b15b0625584af280d578e27a84af0aae158425581070d765c4452a96c1036a0c7caf156c18dde4acc2cd817d2d825be451a5711895e12aca038a4eadf3115c03e8147082247742944a4f820e1bbc35c86a70d76291c51d84ab0a06295c2b08a6720e620fc3f9855726ae293ca578529141e051c1938177036a288aa03c6bf2ce2501a43cc6a10d4e539c723850309ea1bbc52288790aca5be2b87c7f10d6e5b0499881470a52294ab86d0e11cb55c2e376863f0d461adc445856114e2188c37784570ce6166c2b1855f036606d48f79045245a28a41188dc3064e2852b84c6b70dde19d422b859b036a5bee18f8a2892ef1aecb7989768d3f5bec0c981b32e110b462cf86c10dc21a7c41f82d11016170ab84c55f01855c1e0de970584da080a3d6c7b50f595c0e20e83b49143033472d840511415c060c59618adff034c85356fd838e59cab78c02d2de15beeb7986ef0b36158c7c856f9a3de3e442cd4cdd99ba142451e56f78a06141c52c56f5820e1bbc8c84a5b8a06141c52d56f38d421a9402b805b09e55bc637786b90d761bb400c807b085e0ed2b77c507148d5bb62cf86c121f5))) (q (ReplayFast.packedGroup 6 0x5c642f697951c1a09dc425870f0ca2088c18183290292384c702890d05d15e561408237089a386485f87b70ed25c6412796d8ae3349e41088e0d03761e8613b82208ef7175c3bd8e0b05020af415c97190c76184417f8e108ef7175c21c80d3031a176470f8455050a3e9c8a286f51c261e8482280c31c1a01dc0e0877b1c091e8613c80571c06062c708909d2696381c1a98137065a1e7c3d087472f2a0292bc7c5d92ef749e4705533da67a0eea324d02125c506363248e1b01a6063470b819d0332064c7018e051c0e04dc85b85eb0e3e5d82bbbd0a71c295d8685383d51c29582603880732ec10636b0486491c3610e40c68e0b02fe064c70380d7033e06647098e05245209e4037813720855d9682883c0ad4310e406b8824a75f1d1c3af913c8c934ebc3249609833a380a9cec3d91c2d421e1f18e1c8c9319241f197a88c93192484381991c0919260c68e0b04f205fc05f80bd0e9617ac3d19021273a085410b8e091c1e3844852868f21663eac12583531c0e383419680cf00e2070497186f50c92175c7d38e1ea73b0634705817f017a4c4c9ce90dd01a238247068e0f264f092c85251538c3a38620c6d7490319073e2f78210831b073c70f8e03031a05fcbb29777019e454c70e932724ba17ac38f8068839f5824bbb8e03026e073a8a9c18d019e04dcb508e1f2c1207140e68e091c1a00f403087190e421d0c3c8977b22a6384abbdc17f032e5e749148120ad4304dcbd396a1007a5e8c70456a1826e0634067817f2d4201840049276ad435d940c6817f019e43a481d8e0504fa065c7095327831a02f470e97a909a2385c0cc81931c0a381c06792fd21d200f4704418daeb6063409b977685db1d343df83c0831b05fc05e82ed24e2084493c8e092f56383410c977b1c3e01c413b8e0f1c063844bd682dd21664c9c70d8e072f1e034c0c6922920850bb62eb85e90bde17b470f8e1708825a84701818f1c0e033c8068e15016e02c4690820d2ef60bb409492211c115a860cf81932d415eb670882191c1e0d8c1ae96a1a64e381ab04c0bd2d41073e0e793af833e384a0e7c1c52f56073470681cf064a4ebc703818d1c0a0c5cb0453af839a38340e297ab1c1200f406780610e421e448a9d3af22a55eae704821922a7454c7075765af525d94bbbc1931c0d5d9609b8e031c225ddcbd581371c060f6c70b80cf02fe066c709827d032a3814037905520a25eb41f0976507795eb62ec83db1c2d5eaebd397a9833a48fabd3c4410876385cbd2c3d71c354c9e0678e13017e02f469097a31c1208647078e1122a6387cbd28e170bde084482c9326a2a702ac2f4917124f2454abd2c17f04fa11040cc8e05245201bc82157a3819e02f40e292fd24e2385c2eb85e91c3e110480692251c295e86b4f8e08af3f092c15c523d8a7248f2bcec5e9039a38340e28e09099a00cc01580252f36385c2688e1d08aa3ee4380819f219e5df6935977d01cd5e6e22983cea44709bc13e8e0f1c3e039422490d485e3234c21c828101a60bc4bcd8037007a00fc7048e15038a488a178cd210e321c743da83bd0bae49e41088e0d005e073c17782f10d6a384cbc2817f0312381429d951320255e6e06984392ec65884702806f2f32175c2f483bd1c3e41441778e1304fa062482a5799a4ea5dec7045797886e0dc41f657958012047a09cc0c1017a1bd42bf85830b2a16447038e1d06b204e40d45297850e383403882811c1e0a3c70f826901b210ec3399296a66f062c99b905520ae1db40078208a66f00240059336a5db0a34ba98e0a8e9309a41408e0b038208243a492eca7e719cc9f9579386b2201c3ad82e31c4a380abc6c1832f1957ee07e95faaf1b380c0c282ef1c2540a68148064a19f038470380e51c360314056978d1c16433cbc78210af2340acb9950cf818a0384703978d1c1602b48678e172f220842867c0e11c0e04dc0c1807101ca386c06280af01562094b5b84cd0e321c8c38e88070fb65e1413b8e131c3e45143808671219e15fabc8c0c501c2381c0198137030602bc1e784cd2d6e1c643a18124af1f348421b84391c32385c82c844aaf1b04dc13990aeaf170f6470d54a9833e1c0430e94a90b015e26bac8e0aaf0f06141378806af0b01c413a9054af0710e421b843b1c2e386470f97818bce112abbfd029040d5df622487010b2215fabbdc2152ef33844bbbc2e31c15488688c9220aeeb0164690969f00c2382401b81c5007e00d488c8e14aee7067409756a384d209ac13682711c1a382cb518e1eaee3383c10c80d904e219cc93c82a104723832bb7c03d2ec55db61ae8e10aed73eac708576983224e2abb3c3631c215d961b78e14aec7034c03257619c325d7e30e8e0ca4e708e410982a0903f5d4c70580d9103e41443f684410f82175c93c92711c1a0a349398e132ebb062cbadce032e930b8c70847c1904242fcba487c11c311e0613b82210f021932bacc2dd1c215d5e03880731c1a3864221922caeab176422090510eda0ef40099306aea7036413d9751842e233aba7c7ed0c995d3616f8e10a31300040059188ae97380c91f902ca2a3348437947c188725d2c40f87c120a21f4c1de8fc306da004c1b7840122a23852ba5c2710ce610e432651998dea15fa8a8c2710ce610e4b53853d0a7238148cc8189030e38247098e0305de) (q (ReplayFast.packedGroup 6 0x44a42328e1908024b9218bc30b1c19048e22882e7024617ac38f864f1c160c5c707877f0eb30344bb04317805e063418b82810eb1193e09185eb0e3e1d2c81085f30bea193c707809d062d193e17383db07aa48fcbbb45f18be201922fac217247a17c6002820082470b9c70192051c2644ac04c80a1030e0c5c7028e0f0202040c2fa8e0b042e048c2f8978a82470b9c70180e9099a137c91f81228be30c5c70785f30062063469083cf0bae17c41038e1f0ee619cc3ed87a708ce193c2c191988beb0a342fa512b85ce380c074912aa40b0b9c70180e9031644ae08f877f87b648fa18bc2e71c0617cc07480310efe0a04141827f1c16384c706818b00e20c5c90290548eff0b9c70185f301d2008c014818d018603140708e07026e060c3b4c11f208617ac000966c8beb00a4011818d01860b9c701802f1a42060c0c38e071c0a46cc08085f504211d662228e1f0bf6084218bc7470eda049c89592e285d31d643d1877f0eaa1db40e0821f04020a5c88b42e785ce0ba470f828f1c160c5c1458e0d050a383c398c21721b917f60dc8e06862f0b9c1748e1f051e382c07d8e050522384c1458e0d060e07042f995ba85d34fe407d8e0500de03fc07e85f31a421cc47078769062e0ba42f08e1685d3110439980d3019e386c1748e06862f1da43b582e70e62383c1408e0b01f638141418e1304fe383418381c101fa0c5c9fc806f0be617f439996db1c2e1764983805f14215b6e9fc80fb1c0a01bc2f987690bfa1ccc902c0d32f151da607d8e0505ce1cc470782831c2609fc70683070502382c0e085f30ed11cc6bbc82170e6210ec22092048e6303449fc80fb1c0a01bc2f9905505ce030401887312eaa385a398c4ef079e175c39853f985ce030405680fb1c0a03fc07e85f30062008c0148099030206247038e131f72495c1468e1f1c1e382c10b93f9119e385a9fccd2109de17841e751a5a34a3842173d7a305ce115417380ff01fa348494593f8ab771dac3b4c76904494fe60148023031a030c1738fc501f63814ba48e0b01fe03f401893f92b765b6c70c55bb80620b9c9fd8e171f8a03ec702806f0be60624ba48e0b01fa03fc0148023031a030c9fc873b0f8e0dcc0c68d2107de1494bcd86b50c3656eabcdc6ff09e21602b6dc61d2b7756ec70653f9831a34849fd8e170872386c9fc843d1c314fe69fc84870c32195435a84f10afd4fee277979aa7f319bc30c86ff0d694816bc58e169f8b008c014818d018a034c06184491c350b9e0118029031a0b9c2fcc0c501a6030c2238e1a85cf387c07d8e0503125d24705806f0be617e42fe905520a20b9c26684ef24c6385a173c5fd0062460470b8e112e92382c2ec80fb1c0a01bc2f981890e72408407f80fd0036348417392e304121cc435a8e0d037a085c7048e0f0b565b6c92745fd81fa03ec220843f1c2e38647e2844a8bf31b6407f80fd1a4216c435a45f58bea17f435a45f3a7f6387c902818d1a420b24bd485f30cc2198c2fc93f92f555ea69028269295300bc10853fb84fa384cbac92048bf317cc2fc52059c1609cc70682791c26481418580310052008c00d94ef2f5209ec70f802f031a348430d94a909424fec2788104a9531c04a5497ab894a1602902ce0b04da383c0c6802904d25ea413c8e130046030c1398e0d04f6387c0178fdb055a1c0490257a99c1609ecbd3c4551c3d5e8eba68e12af430634097579d825e380abcad7471a4241623eac43b08ae3864789979506e21f52ba3c033230116d616394bd0b69111621d8441087e386c70b8e1900f611123cfc6f51c0e060c06280a71c1e0a3c0c6813701ce384416e8e1324460d64196879f0bd21c7493897a0a12b04dc0c1800321291d360c580d3026e1d34bce87190e3a1ed43a19733023e133400480112f1e387cae48e1708722084bc285d72e8d5e7606980628e9b062c0698001000e000c01e811f1c121d343a392750f7e175c4108e170bf6387cbc7c43b04fa41529c4ce13030a381c0709388ad7b38340388719100e38449c4ce130316380c0c48e0501f60614703818d06c60b6c09781b9061e155c80953658e321ed41ec83df07c6385c70a8e1d06de4d941428e1f088217641de5365a34a384c347871f0ec242cc7d583531c0e050c0c281a4a64f09fc993523d842e2372867c5d72f1d0bc603d844d26ca387cbce8e071c2e385422b818d1a420f9417885d70bb2382c93a828121aa234c704805524f20844706802f0066433c91e93891c050bc61b7843901a640341de81370f7e384470184e105e2588470582df1c0a09ec709806f2d795e7622b818d01c20f942c9976703714d9670b8e1508ae0a141f2868526ca5e66bb58e06a6cb1a1421c80d31a424d942eb900d026e380c02b90a1003600c407f85df2c0d4d9601f836f0872034c30e91451c1a384c038818504ea42d482a87330e3a429c09b8e032f32428470580e926c95e5606984571c323c4c21b8462a4ab0dbc22085d7077a1efc391803f0bda381c92a8e0b05d25c6610b8e0ea4ab00fc1b784410bae0ef43df872309ea495470780d100c60b8c91f5255807e17b4703818d1a420a049d945ed819e050c031459784b2165c0dc42e98c7e1a3c7088fab24aa09fcb73427785020ae411b863f11a610e41db8d21089a1dec70c90bf0f6e1ef43b487c30fda) (ReplayFast.packedGroup 6 0x4bbc70c843d1c2e17ec82c8210820b0a3c081c8231c15017669080310246385c0828e050202040c02e8435088210f421c8e1f1c32386c29e83ff0c321ad437f847525dd01760828e0505ce380c2f980e9004600a40c6805d024e054470f960908aa030c09c8e1b247643f47038e0f026e4dba09cc13903fe381a09cc1511c3e0ba470585f3004600a4b278e0f02721ef43df90210e4617d209cc1231c2e0ba470580290046054470f964f1c1e081c9dc85d705ce380c2f9805d024e04e4b04913b0316384c8a2867d08aa041470280311cb60eec70c836f0a7a0ffc70a841b22a1081e0a88e1f05d2382c011802903fe381cb27971883ff049c09c805d0246385c17388251c050546093813900ba041470281231c2e0b9c701802302a2383c87e8e1b03fe209470341ff824e0544707805d05ce380c1748e0b027217cc0918e170bb24cdc709836101c20af49318671293905460918e1705d2382c2ec8127027201741738e030be6008c014821702a2060c70390ed2ea6386a093c05d05d2382c0918e1705ce380c2f981ff024e081c70f85d9266e384c14182891c1e383410b92ed209a386c3b987bf24ca5d0c70c84131c29049e02e82e91c16048c70b82e71c0603a404c80d11c1e0a1413f81271c3e3834ba2874a840f01741738e030be603a4148828b1c2638340c590e283ff01740828e0505ce380c2f980e90a7a386403981ff040e387c1488e130316415a103c1051c0a14f470c852500ba0ba470581231c2e176493741ff80ba0b9c70180e90132049c3a287c30e9101761748e0b0246385c1738e03031a13342688e1d00ba034c06881391c36383c0608591050a09fc2bc8e1f1c1a176497193350e9101760918e1705ce380c2688e1d099a0ba470581051c0a008c014805d0306062c7038e130b260f0c70f81ff21da386cba98e0f24a60d8497d41ff8b2603040ac8fb280bb048c70b82e71c0613341748e0b0be603a41038e1f2c12415439990430e3a1db419683b90be20ba470580e903fe0174384432d8be641543b6905105d2382c09185f91c2d081e10382e91c16048c70b85f30bb219440918e1705d2382c2ec863f020a38140118029031a01c403982b11c1a3864226853d0186560c30f940c840f0ba470581051c0a048c70b818d0182081c03880731c1a3864145853d1c3e160430f85d9281a0ac2103c32d1c1e0ba470585f320aa1db41038e1f05161cc470642078246385c2f985d9042e081a196c2e91c16048c70b85f3050a09fc70f8e0d0bb201c40fdc1fb25c50ba625082871c1a01c42f982811c1e03441738e03051a384c0c5873b0f8e1d2439c87a3018203a40c682e91c0e0d6482b818b099a160437a832c8e93041470281231c2e149429e884b1c310ba625082871c1a01c42f982811c1e03441738e03051a384c0c5873b0f8e03040828e050246385c17484cd09a238742c9832f1f663864292884a85d312841408e0f01a20b9c701828d1c26062c1438e0d00e217cc17444a1820a381408180310036008c014802f1a4208442f1960687871154380926a865f113452942e981d2415a0a8d1c5106e0f0a082c1050e92387c1738e03030e01bc0918e170be603a40118029031a0a147e28151018603840728e071c3604dc21c904282a31d24bd341059c1e05440828e0b0246385c1738e03004600a40c682e91c1e0cbc70980d10e92387c1738e03030e01bc0918e170be603a40118029031a415c26684d11c3a11547dc87012ef90cbe0a880d10e92387c0828e0b05ce380c0c3806f0246385c2f980230052063425087330e72210c19787c30f4613342688e0d1c3a1154061861d1c320dcc1f785252b0615e437a8593065a0d6470344a18246385c1738e03004600a40c682e9886a10e4061923b1046381a0a8c0d10e92387c0828e0b05ce051cb1e8e03030e048c70b85f301d2063406082910516384c706830705d20cbc0a884390a4a386c334858120ce128483047498e92383c06890348e931fb406081231c2e041470585d905ce380c0c380e9031a09fc1418e0d1c261d2418384cd09a2417481a8e1d0ed6034c3a98e1b26e6054281ac1231c2e11041738e03030e17cc037873b0f7e1ce481081051c1617642fc47ed8246385c22081051c1617641738e03030e01bc2f981390ca31ce439d90210f7e17e68a682088273008c014818d0bf104160178139020a03449c08e0e820b051c0828651050e0a34706832f1c25194609c94a8820b048c70b82e71c06008c014818d086a110421c8e1f1c360a3c83490ef01860b2408284a509421e7cac14139aeb204e2178c7012b0504e617381472c7a04e406980d11c36383c14090b305920bdc1b180cf1c0d04e62eb8e130bd2048c70b8e1f08820b9c701818700de17cc07480230052063439c873b100e415c3d187bf0eb613342688e1d0272194470790ef1c3642fc70c83e105e119461738e030bae384c2f48e1f0246385c22081870be601bc39c87a3100e1d6c0749057099a04e42688e1d0fda00bc1978e0d206a0c0c11a82370c625b6432881231c2e11041738e03030e01bc2f9818d0dea0c9c82086730afe164470d503585ce380c037818701d217cc81a432f85ce380c037818701d217cc84c4139830e0a1c14092971c1a383c70d8139065d1dfe3388673228a387a327c03f01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x9de3428e1f1c361a2c69086f304f61c1c10a8e0904ee38342998e1506de412213bc27f2655093e70b83c50182093c378865104ee1dec85982bd1c3e386c338832d2e6a382a196c237086a09ec38382151c12092c70681c10f0109de32883c5065a382c3ea8e1b04ee5e9a3f6d76d1c2509de13d8707042a3824708824b06ba4e2413b470781a6233a196c651055e0f1421a80c10e0e386cbcc80cf0e924034196470781825dac37fc6ff1c0d19461e280c122e20ae470f868f1c36587c3838e0b1c220d8c3288e068e0f09ec708836306ba381c709818504ef1c3c3f6424f8182348413b92f901824544345938d049e09647068e09042a382c7088fab06ba381c0918e1284ef0f1470b8d210faa386c13b9171089e386485f87bf0e465d8c01e916b1c1109de21a8e17078a1f5470d80d312fa1c1c70f93071c1634848d482768fab030405d80b5031a43ba2fec8431c250f165298e0b078a1dec70f85d91c2e294c70583c50ef6387c13d83d907b60f5470a84510bf91dee34295b28bfb063402d9045007e386c0698e1d0bae10ec2fe807b0896030c2778283247e5af403145fd9c3606343ea85830b0a17f21e2ca531c1606341e286850d1e0aac70f8e1b04f6176470b805b07b60f5470e8e15007e114482280c30ef601ec3ea83610b0a381a1e2ca531c160f148b882b91c3e09a4141827f0bb2385c1ea8e15007e1dee1ec83db1c363874069843b2d7a05462f68150878b294c70585d7031a0a9c7e28e1b01a61dec70b805b07aa385401f83c51c1a09cc0e08451018601dc016807b1c0a0f3c70c84ef086e0dc49bf8e02878b0f5402d805d031a092c8228055078a0f24ba38fbc8ef7294c7058fc50ef6386a3b3c215037a00f4bb181e90ece1c827e2c1ff1c3e17649ce4a538bae0a0493a927914a6386c34790b30572099431d861107c64002529c5d724f2063414092d314a6385c469877b089a451a529c2810e9908161028899807a40a2425d00b0421210e1b08e06906f13bc701482584e241523f6c44d1c311f1e02e97a08f8710e489347599c2e382cba997a68be31ce440390210e3217c23a6d795039d1d2e0c684510e960a0439992d28e970f6c2288d211c1e1d2c1e784cd09de4164701923f0eb21c643a1874c8f3f034c1468287051e384c7068e1f031601c4bc7474d84220a34092818b1c251d2e069803306da0dd41be8e151c3210dcaf78e1f0ce65c92091ce110e96383c14087492f1a033c02c82e30ca2380c70d81232bc643f4914412381ca063421a812321a91d2e13a821d00e21d24bc680cf05261d2c10c8e111c120b8cbc981c51c061d34031805900ba00dc01f8e151c9a0f5470c843d1c2d1d361ac871f0ec238923a5c7492f1a383c068805d2eb2384c1ac874b1c220b8c17282d91c065dd484a92768e97384c70680771c0a529c18388988e9304dcbad473381c2381c07287319c361bfe708865185c60b74701874d1c25187e01e80c50bda0194703821901c2383a2fac26d0e3a1db42fa45f9842e09b406885d72312201c21d85f38bce387a2c8ce15007e085c3bf91291c321c8c3ed87190e8613d410b826d01a2112c1ea84cd1c2a13bc70184a11c261dfc92e80a1030e193c70244a19c06062cba54207888209c406882071c1a01c425097511c15128670e82dd1c260b8c701923f09a2062c3dc420784e2034410392790941106e2d585d4847700f413880d1119e0194705871900b21de411d42e99c1a0614bc2423b831a09c490d88cf1c1a3aac7054207919e5dea0ffc41b210e175c11d81ff1c1e11243418e11040e0ba4705821704da381c06881432efe01a220dc23b03fe383c22486831c22081c1748e0b042e381c1f18e1d07be385401f8591228a384a174c0ad0bd219bc171879f1c0508ee224818d05d2421c0ff8e0f083609b41038e0701a211240c6814300d21c843c883df1c2a00fc11d85911c26218406185f300ee060470245f3889206340619757024640ea2c8c143233508ee148828b1c26383411d910a82070614081441b8892063420d44a1842e382a103c449031a038c103841b842e0ba670582e7851e17a4969420781c6034422482e70836383438c877905d2382c14782068837019401f832d87be3852174d03721b90b9e0718449031a01e414596c321f2016c7018e1707c6387491f84d100d2438472d9152840f063402c85e91d5649c4706921b1c1107fe10385e903fd081e14280e50892063496981ff9c16384484e8e0707c638741ef8e15019e050c01f936500c50546bb38e06827318c4133410586e610fc3da83bd0bb2382c2eb8e5b099a1eac3bc807300ba06340828e0d1096149409c8e0f050208440dd822506060c1c8098e04827301740c680d1100e062cbce410586e610fc3da90cf0779040e1ac81a88147381c09b81050206383c343805b1c2e10f470c809d0146016470580b9015210d469090af1c120ae412c86f30af610542444105824606340828127850a43ba091c07b1c3210f49ce410380b2040a082ce071c1e041409b809d014210d40c680c31046382c0938e1306b21e7c09185830b2241ec0d48e1d00061d7c38e85ec8247381c1ac8105014210d40c68d210afe15f409184cd1c0a5ccc3a587a3222e383430d920b05b23842091c435031a3484091857e824f381c41197888247) (ReplayFast.packedGroup 6 0x526ba48e0b02a2085470480070026038470380e51c360314056818d2706092c70a82b7214e19c434287231c3e1f6c2228149273638720a8d7491c1607fc81b80070026038470380e51c3603140a8886321ba1c74706974d1c26061413c978f100e387c21b9152840f5d2470581ff0f36001c00980e11c0e0c0c1988e13030a599a0ffc007002607fc3998e0a83ff1c64003801301c2381c0728e1b0f8e13340628151042a382470881491c3a050c8538e15270638341ea82731c2e10e439a82df2711052627087c680271f1c1748e0f2e92382c13682170f8e13340ff87190f6a40dc10381490406004c1df42078f8e13340ff87190f6a383cba48e0b04da085c81b8e1b08720eec009820083ff383cba48e0b042e05463e38007018a02a4053805d1a421b6c27484e11c3a187c0328e09007e08947dd92211c29041627e850318f9001e0038e1708a2081c10e8e1b000e385c02d81051c1605440c681ff1c06062c0c381831c263814703922d00ee3ee47068e1f0ce60a8491f88530b264392150c0071c2e05440828e0b042e081c0ff8e030316384c0c681871c0a01dc02d8fb91c3e087470d8673245a3834173826d01a20cb438c8721206e1e4482682a124e6175c11b8e09202a0f3a196c151020a382c10b80d100d10b9e0038e17079a0b9c709821d1c36001c70b8151020a382c10b80d1065a137c70e923f00d20f542c8432d800e0ba62778e1685cf081c0038e17031620da103c21d1c36081c0a881051c1609b410b80d105ce385401f823b216a1c64005903704010b9e00383d51c2d08ee01f9762844b0b6c708421d800e4e72103c0071c2e5e2c0a881051c1609b4068821703fe081c2508e13000e385c02d843b086e387c70c807b1f71081e0038e1707a6137c70a97a5007e02840038e1702a204147058217086e5d8c70c87190bf2112a0ffc0071c2e01740c684ef025d07ee02e818d099a0474bce41498bb207ea003c0071c3605240fdc1ff1c3d05260a881051c16048e136821701a2233a003c3b702a20414705826d042e03440c697530eb210e470f930d0bae001c70680790516030c02b8e03024621742f84123831607ec7094007820a382c0a8821704da10e4068930d0bae5d4c70f83b70eb207040038e130522048c0fd8e0322fe01dc03d8e051c320dcc2fa877d0f8a08940a483ee83f734840c381831c0a381c8a2867d02ca1bca091c1051c160704038843902a209b410b80d10245001e0828e0b038201c421c815104da085c06880070247461482a4007887205440828e0b04da085c02e818d0316380c1008773206e1c6491e8007025e13348c5410583f60a3c70f8151020a386c1438e0d00e20a3470982690166034413b8e09024610ec068821d038a016402e8037007e00d470a839903ed048e0a881051c36081c70b823b0245081e2f7874a8247385470881fb051e387c1438e0d051a384c0828e1b087603041db836f07ca048c17182e51c0e380c3cf905107761334381926a820b07ec1478e1f02a2041470883d907c60f7c70b8e1d1c2a49541034105850e3834038828d1c260a3c70f826901a20f641ef8e171c2a11041b7803f00ca42d438c8189030a1ed40828e051c0e0eec70c8595099a0cba13bc03d0432019438c8779243508ee10c8e09038a489210ed75d216907ee02c815101a206340fd8e1b208e3864039823b1c2e087421e8373043207fc7048e111c3e49c416e82e304e2175c7098e030316414a11dc1fb2f1508760fd8e1b00b205440c68447018607fc70f823b1c124bfc93841fb82a2087470b843903f6175c2f48e1f04e219cc13b82e70432382440f864c85cf0344bb18037000e00fc01e88211c2a38243de85d3038a1e440fa8237054109de38c87b50f8107ee0a88293031a49c4704803d04325d8c39087912ee25e9c96941519c1e05440fd8e0b050208762f7874c83f7087470d8e0f02a2016c0c682e703f610ec21b8e1f1c320a1403d80c283f70ba413b8e0d04e601c410e8e1b01a6383c1e281fa85d309dc70681c11c22383c1e280a127120a0c1ae877b057a0ad470f8671046e1e02173ce0f08a2054213bce0f02a2016c0c684512089093e01f9128843b383c1ec8151878a385c10e81ff1c3e093c1ef8e1506de0f7c70a803f07c6387422083bd0f7e1c8c0a8424f843a1a3c12796911c15093e70b821d0d1e0f7c70a836f03fe387c22083c5077a093c82891a504ee0af47098e0704fe033c1744277843a1a3c0c68d21042a0adc2cb8e08849f1104b2d965d038238249938e0c843b093c70b83c5031a386c069843904ee386485f90510fae08747068079208a435470582e70faa19c434284651c3e491413d87072706085470442e780ae380c173870f04f21fb2173c183031617f210ece17078a386c13b8e19217e1ef4810821d25c6382a10ec21d04ee093c0c688d305ce18a213bce171c3610e4069824f031a01ec86a8e0b04ee0cb43ea8e0d057a1dec70882831c3e384c9c486508fab06349a59044865b093c0c6807b21aa382c70b83c5065a387cbaf843901a60874708835d1c264e24bc2876d25c50cb621c80d304f61c1c10a8e091c220d8c1ae8e071c2606141968e0d0ca35e143b6905c865b09fcbcf4277849e063403d90d51c16386c70b86851c3e09ec38382151c1209dc157912d1fc1)) (q (ReplayFast.packedGroup 6 0x1f56bb1843911491f1e0bc804902ed1f06027804b02f51e7e8da8e5a8f3718dc7784781a69a17fa3bfc62704ca113c97b477d8c5e46da3bdc033046a0a2c9c747598b72047a3a6c74d04320854775474d9dba085c76d474b8c6e4b0a3a4c64127464f0a399c6c70dee1fac8ea885b026226ca398c631045e0992383c45d0ce91bfe40587932596170235ecbdb152a2c149e18bdc8d0f195438146598ca659a2328c65922a9187e1c685be8bfb19f432885fd278a187c64d467d8ca217f436186bd0ac21c0c1a3833d186e0c6464646518d7e19422fec6bf0bfa194668386bf17c61b0468586c319ea2ba433e868719b24a64083865127d23422328c5a90ca11a1e35f850714a919f635f8ae90d82342c3618cf50d261b9441f880b0fbe1e1468485a90ca23364259810d14a912ce34a84b28ca352fca13464f8c7a099a30fc31f17b117f636186c10cc234142b08cf08bf72dec5b5845d167d17c69be85f10a0e142466745f9adee33722fac07b089a49422f8d37d0be233e22f9c4751f6117c69be850519a9165e75f81331d1111162228a5d148213dc52545918332551a26ec2c5244d1286b24813b02823972222c4452ac628e2222c50327950f164f7832f86362812196d5ef0c450c5e13890ba85d31adc367900128f20bdc1b288d309ba5882173c59f2cf10b967608e9a857718ec2ea4253892252ba112c741022108761f3863f1c55081e0779130840713e4a2941ff8c625b9c130863f254907ee35086f2839f0c745c4418da726391ca864151833e15fa0a4c631045e189a08fc3f722ed028e31e95e4813f03740258f9d012d017606a882480270a1434382ba801719bc227862680130fcc003c62f235d0016002800b1c1500160098e030012381c09b8007018a028c704803d000a09e470982731c1a027c02e818d21d2381418593092025028e00282791c2609b470782731c1a001c04f80131c0600247038137018a493c1858e0500d240ac85b409f800a002c705826d04f609e413982151c1e387c7098e0d1c1238441ae868504960ada005c0091c0e001400380a7031a5d64709826f24461cc47074009800e038470796a3000b00140048e170142004c7018007018a02bc0058e0b013e10ec21b8e1f1c320df405180e11c0e04dc2f383d5079e38542669791214d028e002800b1c16027c0048e170142004c7018007018a383c10b9783205a137c91f409f8026380c0038e1b2476039470388231c1d002e0048e172f16002470b843b1c3e17ec3a540098026380c00384390882386c91d80a31c3d00160028e0b2eb20022002c11f000a38240de9183000a382401e811f0439001608f80131c06001c054805d013e04dc703923b00161c6411d8e15000a1dcc3b687bf029201c40398e0d2dfa38620a4c0070026380c09b8e07247608ec70a923f018a41540fd83d31c2e435cbb14005823e001c0098e03013e04dc703923b00161c6410080052ec5002e00480131c06027c09b8e07023e001c0628d21206e002c40381870402437470281bb1c1a47fc0b282530de5002e0058200813f00240098e03013e0d4c0a8871f02921d8470381831c49054608f81ce82930d7c708409f82a2383c08f80090026380c00380ad031a027c0a4818703063814703923b039e1c6439190370fb607fc70b97531c3e1c041a890dd062d07fe00380131c06060c703923b030e381408f8009015e02a4053805d1a4246cc0ff8e150c9e19cc2f9877e83ff014c1ba803503763eec10184ed0bae44ba0e7c007018a01a20a4c11f0292001a04fc0131c06001c062809f2059054608f80131c06001c06280e11c0e060c8164149818a42aa08fc0131c06001c0628217042a383c70480e11c0e04dc0c181508013004c7018e130316001c06280a900ba0524705820700e201cc0048e0d1c3207340e78e152ce638240ff8e1b247603947038e0f026e047a0ffc05d00e238340e680731c32001c05496731c1201bc70280090002004c701818b018a115c0ff8e0f01ce047c91f82250e321d0c97084cd0543164c19742258432087600380c500c9047e08f902b2d3d073e10380090002004c701818b000e03140e78e0f01c2381c09b927700c5073e103806f1c0a01cc70c80711c1a00240098e03000e073c91d8e0706b241f20e7c21d0f6a073400380ad24f2073c112421d800e02bc69087d324f238442f485e30db20b6470f86b51f8614fc2009610840f004c701818b000e0314056880720aa1c643ad9051043a07fc1038e0f1c2a08ec10c8e0925fa49c4112ce170bae1f0a10ec0131c06062c0038e1b247603947038e0f06b23892103c0131c06062c00380c50152029c02e8d2103fe383c70882d905ca081c704803d043242d2103c1c5244107fe00380e10dfd05260098e031c26062c00380c502924c4c85782171c12383c0a8c151100e410c38c800300c5054600380131c06031403880091c1a047c9c185eb1c2a1c7c85341498026380c709818b000e031409b8e0701c2383c10b85f10002002c8c1923c8027001c06287c7099a004c0708e0703fe1ed410e814902861d247088e1d1c160b7c2718e131c2e061413c93be82935d24705821d03fe001c00980e11c0e03140a882151c12384416f8e13030a09e440380711c1a493c0a48353040d0876003801301ca386c3e3843905d1) (q (ReplayFast.packedGroup 6 0x83c17e50a7820e4a621a8c3510506512a442c26d01b25bfc10b8884a133084493c828104bd42565488bc52d1e2f0a843c665235d41ee7d2961109e51c462028710a0d712544434711886e1c42834c2bd04bd4196320870696971ac45a54c1d982e140c60e427584f209d47a24e5d8302397244ac5b1112922960c088a4a0c3060cb99505d81ae4e7a82bc6c70ded412635d94b6a08718ac9f650418c72481a775c0bd1dd5052e0c4814aa077100cbcb50358872455a33ec5830cf940ce12694faa05b08dcb9e401381ca004a814c0c72d31409e157968aa04302c4b20501780725afa468c44311a123ce31588f29d5701647554019805a006268ec6dd1a393ff631b96169fcb18acb624fdf80da5a5a7e8c4952d993f1603a96f082bf06540af4fc3893a58ca7cec2c92bf93cf60e695129dd70cfc8d04ec1a68e1bca010c14321a5006600c80209d6b18acb154d1d8d7e3472751c54d25650fc62a383f08b2314f42c84e9b809e3ff272ec0c9034d391e0c396b0813f095c04f4e258a9a166a711c23d2d6538860c587389c3f065c9164e1d8d564eda70dc115022616ca70cc38d0a065b9270bc5870a4e115c1f384289c2b4fd43724e13891a477a708c29308ae19ea707c59f2ab6503c30f4e0d8c6e3e02705c59f0b4e546232dc65b278933563208cd49c13123436185030dc641c441f883d108e1f7c3f388052df23f2426b96610b0e011c0c18131021e035c3a091149c0f18fc89b4e05834614142c4451d8a3a04bc07980ff2751380e2a7906b2421348695c86de9a17153c7f24d09891e3fbc29481072abd19e637c8fd10cf1047608e811b2065341e1a692f29a0b072c2e591bc99f3084c0de82430196010c8664cf58dae13ca678c18510a13376b1983fb0ada030a3a4c2990e91225633091af0c5218c444a4cd799ae141c5264cd98c4e1884145866e99ab4ac433a4ccf8c820b9a621c551098530de03890649087210c7108e2296f703840dc4b6b8466075a5a5c2f705f20a344254b219dda04dc7574ae99e8a0c1c7a74a398b3e187a4dac9b51472297428289d915670c7c4ea4a5d89ea400251cc9b5147218343038b4914f62d2c2cf8a4116a22acc31f8feb064a297433d858516021e1440987a906360d6c58b8337164d2ace2cf867714bb20a44058785160129063628641263a500220dc62d083528e651c8a411369292e18d8b209483141427a89bf053a40044ec4a3989ea19c479e8b27200226d62c1951a881b117c065840c928f10e423248d5808a0e3cb4a8080905b167434992a70c4519fe2848ffe8b1f13f49ac453b83e607dc31b909e88d717dc8a341f588aa29040cf81790cfe07d451c846b00ee3f8424280e688d714ec35d86ed03ea28e41488701148205e40be80f508aa163c23592b325de577c218446b80ee067c0a8958308d614f49b4458f8a761aec37681f514720a443808a4102f219fc0be80f508aa163cac1853d22be045c91a801d27c647fa2c7d1450a761a8435d86ed0d4a07d451c8291033e1c0452081790cfe05f407a807708aa163c1e692ef22be20b4b2c93e723fd20b61b582df09e60f8c073458f8d761bb407a8701033e0a4422a855720260c2c525915e8a7707d451c819f0e0229040bc867f00ee0c9422a863f0662243429d815114ba1bcc36c858f0d6a0b5c9cb836b01ca59642cd84f5105a181c46a90172b1120b61498331064a181c4a3882d0df9251e33b882b10823a7c6218a171f1231aa46cc31b1565179618d8aae8a7729047ef86db033e1c0452081790cfe05f407a83312c3a24340fa8a3900ee115431f91450a76179c94582eb0bca13ca456d5b117f9179627a83e301ce59642f287170dca21143898e9f254a31a22f2c5e5115923565ff831b18d122b628c95888bcb49f419292a5104e3e2c37e95e683eb067c3808a4102f20c9422a88d503ea419c2bf815b0db64cfc27a863f0bca405c9a089108bcb251c48b41f5948205f40fa934714b907d6520817d268e19fc52080a90de618c495a819f0e0229040bc867f0de605f431686310c2a23542f2805b00ae005c19284550c7e0d7446c853b0b02501c012801703ea22b229dc53b05ae4a2a46cc0f50a36045a46aca410d6e181c52e467f8522067c3808a4102f211541a8815b02ae05f42c093ad0db619fc00b805700b6501c08b48ad915a3e344c3888f11b2141c71d48ad80b2015c4da88d5115a222c0f089250e99297649e91448cff0a440cf8701148205e41a8815b275a11540be830b02ae01dc33f9145239624f43158f810d46577c31394150d035cec1ff467f94721c0422a819f052229040bc835102b6160436d82c514ba1bb42c78ae90d69163e2c7867f0d02039a574c70114820a440cf817906a2056c22a8581275a28e426d84830b352976148819f0e0229040bc835102b64eb422a858102fa0c2c0ab82c500ee16c49668627149611acaef843294a7060c0d34a4ba82a0ffa520c5490a9e4eb251cc701033e0a4422a8fb9245a01dc8b28179252a152483349b38d021bca4bec13f2279234e09f9134914b04f4ae048638aea19721b2c36706ca2176b278702908701f47108ea304863ad241bc07d047a390a412c6552789208e3db871b0776027403148219f4a0f9422183fe903f04fc89e902722691cfe076873e8fdb02fc055868f0911) (ReplayFast.packedGroup 6 0x134c2b589990b121ffc3ef951d122121ce17081a100b621cc45185031dfd227600b8025113a07c2439d32511dd18ce12d82b885c3016c05d8023002e134c08b817d05c210941f196f30de50b8600b8023022e016c26984cd248218cc170889d05ca05f402c8873133e1d341b48325067a04f4756487385ca016402b825b0de61a9c8498e1c85c30b9400b8023022e02e40548025057207c4457899f06d20b9419882e08c670b940be83530152015c00b80250c6607dc4398901012e18d43798d3d1aea57cc6a8487385ca0164157863723b6479c439899f0e9a1bcc31f832512720b449d0405b85ca016402b805b119a0abc31b854f113a3b0437986a70d420bf40da8325067a1d3449c8eac919b153c466805a933f01644cf8215043239da466c2e5016e02a402c80570046005c01281b5238a562c08b9539098258dc35386a10d46025c17e92d523fe047c809405b85ca02e4054854f1cae0ae402d8869036a0da4198886c80b7153c72b805b020e009400b81f1017202a415c82e5036a0da44578e6f0662146c170c31b2645016e012801703e202e405482b905ca008c0da82e106d20cf402d8117119a22ba02dc2e5036a02ec05b805b00ae146ca03859b26921602466c05905ca06d43a680a9002e58dc4cf8939012e44344664e5785ca395c02d805900ae227431886f30d4e1a8435186b9268e0bf4192835f06ba0cf43a686111272222c7c7888e9273016402b8939026e085c6a94ead91164d5c4474e6f80b21d3402b8ebb124a39841099352913b005c01291b11139395e70e95a5017202a402c8017004a0ae40f893149c3b016402b97289c17153c8374cb98d76152c42f499f80b239ac10b8e6e915f02e405482b900b2015c00b802510d207c445789390e99263673b82151cdd22be4858299115d22d614989a09153217c15c489b8a424002260c2e50152005cb1b9355098121ce172865523b513068b3809685cb0b9483c84c08d17151480844c18d1621cc99682e5017202dc10b8215131a505c9d984c090e7226c439932d017202dc02c8db11d663c2c9c582191e99226e439932d017202dc44d868b11524d1c9c5898d042e08649a748a990e64cb402b9353028204ec10a8e568d17009400b81f70d160b9244dc87305ca0094454889b116922a62608873265a01640a1874c913746f4345c60d0601130626080b9269642cc30590eb238a1534acf44c190e64cb444d80b9016e02a402d8059114606e40d1899f0a12141445a934711521d349a5868b2166183c1f2898109821bca4cfc89b10e6228c0d180b7015206e499680571cc23acc45482151dcd2636439932d00b2263409d8f23042a3d324c6c05900ae262e75282151d5925c671d813b108522a61728023246a22a4180496ba06e1c6491e496788720eea4afc52507fd246e292814c920f18ec7c048b580ae3952455ce0b120d193e04a864e910f026403144a1a056391a172c89b2636015c011801705ca12a408b84a11cca164c4b842e5916a246c44d96631136015c7d0888705ca144428d88aa910f02dc05480570372146c02c82f31c3a267cadc8325110e52fca368389074e257c280898b1319257e428933292b712fcaef491b80b2015c70e899f295a56e47d688e38a321484269489b92be256c05c80a900b2005c01288e312ce183444d82bd03ee4c52471c96b12be256c05c80a900b2005c01286dd11360af4308931503e2238c18d8027123525ae4af80b90152005c012860311360af40fb895b00b24c524afc96b0c0a257a4b5c95b00b601644b58cb91e923c9c78185d91e593d263058f49113532e600b8025197125ae02b895b00b259ac4b548158b3e20524b5c63f11c64c648ef8f8d12d5256e4ad896b2632238a705c05b00b216c4330940c92c71694705495b92c60c04303860d1136257c520895a92c7258c3078300a3bf183c4b351c58a965bd28ddc1b12b6d46de1198314a36b0144a90430d8c62484c90c41d38d6a0c340e951b39e321ba479151a98aa6132a5a9c6bb2bae12ec74d486390c60d048cf4b4396862d4c27c8b469467140c58049db93b628ca8d2c077279d38ce18d8b168f7308e471942ed85da0492006c7b9001a4cf28cdc53d2335412e037904aa34314e42269610a337137418790129973182c0fb4b7d96fa0a5c65c519988820f023a2c7450eca0e428c5c51b2313152c26544c99f0e1322829c36f20a54616a95963e888b17c422250538882414a8bfc49118fd0e4e2578047072545c635a916b894a128c01a45f38c7a17ca8b2c7030b01457e27c850315bd455621d867308cd0bb622082eca2a7064c2cd50878b56421c66c515189763eda259c7df096545360a4844f23c9451e02581f684e7121c3484221838209cc110513d8c6216e41168622a277019480b803b000944c6117901ca25f13e4acc512da06a46ec8cb480380f2200a2e1c59f03c6170a7ead1f51fa944aebb982fca25307840f18b10a24f10ec9f95117aac2001288accef0a0a3462885c17502fa1524b0e50f99f7e391a874c07104d64152872cb47136a2d32871c22f125112de1c684b70c3d0b861b582e106d1437611681d6a1af0fdc00350d5869a5952869c6c50df5433e22e867aa19b19848d750bbabe200d42dc92cca16f0f9c2954711819a1c42857c3a3083542ae22783fe841f)))) (q (q (ReplayFast.packedGroup 6 0x2de41918bfaa4df0a041305217842257bc90b520786362f0a77ccc2709fa30aa082c105191e13e46404e8b9d1604f477c43f187e215fa23fc2812d6911b623f846d0185334690396ef19a1499618c831f1715497618f9498a4af295c2818a3aa4ab0e5c7595253868e1b543434a8b86720da253aca8b06360c8c53a4a8b95160c745395251815602bc2be524f815654d2923c33b067211c2922c6bb092e1ad2920c6bb11523f0a238c471090a030a8ebd1d710a9336eabe8cda959f2b3c27e8ad2a47f0d34061434586860d14061523b95420c7c5634e1b8aa61abc70d84c4a45b04dc75f489d858a2272914c261228e098a239c473018540beb90902ea4475b2c2624cd799ae27c42808bba99af13e428389f29487335c27c8501148533ee9118cfb0a122932911c4fd2af1488618d8c5089b3067c06143b7876e046426c521388aa4f12908c5430b36157445552078a0213e451d520597ea480618d8c60a3fb1c5418d8ae709562aba44ec89d062147c618d8715188d477e16291df062147be16294cb068e477eb1082fca3971aec24b96c907520e5c8e1c5b11f8519ae336866b018546f62a98d6ea34b0c7c560518d9f3a30528c2c33b018545d61c48fd4a2e3123c70b516b864a20b245ac1b50a9e1afc9ab859b064a115c45a906ca2c359a433186650666569c061506b8262537a287c50f20d543f61fe86209c0706d494a8e028a5b155429650ef8cc6199406150ed8d7643362a9893ca18b1bc41334f7788ae594a773d2790c4d3a660a98f8e9ca315cc0614e4facaa030a19ac553066a131424d80b6924b2494773813b1d3105ee0bd84050806393a0bdcf770812394205bc0b702f542eea7a8702a1670cf41b450938aea404a19fc5650ace0cfc73b5079858a0d1cac0957b299d0c360ad830c9c2338448a4486987ee21a25a9c26104ca233606e82bc90c715cc43148939126159c46648938a9e224a00bc01716a5132600b84c89007005c4015075802e4692838c0172ca1417e00b9170a08f005c8b55045802e4612815c01721753a6e00b8e9a90bb005c42e4e1b802e386a66ec01719b9387e00b8e1e9c07005c7014365802e0d92235c01708d517d600b85f48b67005c2d94fe3802e3f8a328c0170ca1218e00b8862a023005c8234fe1802e48827e7c0172ce5049e00b81269f97005c97549df802e277a7e1c0172c0d16b600b85ac9f73005cb89469f802e1a7a7d8c0172ced3e8600b96c29f23005ca854f8f802e59621a0c01706813e1e00b91f08cbb005c32e4f49802e593a24fc017093d3b0600b8fc29c9b005c7264ebb802e58a2199c01706653ace00b95e89d5b005caf84e77802e4b6a737c0172189395e00b94ee9c3b005ca7c49a9802e545a4cfc0172575266600b92c8930f005c8224981802e494a49cc017245924b600b9246922f005c92b42a9802e0aa2488c0172385242e00b91ee9203005c8e548f3802e43b2477c0171f7123a600b916091c7005c87e48cd802e43ba457c0171fc1030e00b80c29157005c7c84035802e00d2454c0171f0d228e117821e913f056ca65489dac420bda44bc2e523c9224e00b954c91231a6430f488f871a258434ac7ff0f9d1a4e1c68e190d261a5495785be9117525c90048778a0e17da439c0172b525c84a6292bd0d461a8431a86550d0e410c114905f0d2114b604a959302f60f9c296486d8aaa59ea434c62f2199218631e809504c920c600b85652396504a10fd175043e23ca319c02f28cd17dea4b940482bb1b4496b4087802e46fc0ae83f70c560c2c23586251f7211fc043936889a708bca5d8148823f047c18591be823f18bc1fb811f0c4a16c48a242e7871a0b9a260c6b505cb005c2fb42e18cc259a210fc5b72cfd02ee2a39120817320c438340b7ac5e05f2054c6351f61010e021823f037e01fc83a821e80b70d84bb4405981c24f3202bc0f3025d0096afd812e802f009400b900105c90096471801680470dbc1c7401781760094172805900ae005c1b180b6802f016c00b889f0a960b849a38025017202a48e288a8802f0b8401180170952045a170c05b10c20b9405d82e1036a4cea170c0bb004a0b9402c805706ba130417086a705f9130601280bb0d420b8617280b90152153cb1b84c10c661bca05dc05b248202ec44940b786c20bca012c05b1126016c05b80250d7218ec18d889710e6568c920402580b602dc00b802503ee4e14ae140bb90e6570a05bc3231121016e05b805b248221a4439886c816f016c92082e111460b9405b8023002e134c4d4811710e621dc809888b122223bc28480bb067a223c0d090710d8222aa447c55511d20b940ba8369231a0a4c157890b08ba4eea05dc0bb016e15f2445c05b2482134c43b88731352228c9928505021a4d0418d892d0e2a12cca0248778a920b82439c2e500b2015c162833105f919fe27e8fce85c30b8402d92411352134a170c05b05c24c5c17280bb016e12ac2be42e185c2068402d88a310e6222c33f8877115e223a33fc88b10e60b840d0805b1146142444e89871f9619fa44ec05b1146222c43982e103422274457c6bf20e122764518509034216248fe810d122d222e17282e1115e0d8c4c0888b0046005c08b889d122204344cf48af85ca0b8402c805705e60d8444e931490e721cc02d88a313020b8444585050342) (q (ReplayFast.packedGroup 6 0x306c8428c16988b31148428c2aa9f7312c8428c3099bb15b49f1856919ba3e3c1148260a9f30c6c58c54f59e360f84a768f0aa5fb4bf45e254f195fe0c745c041cf839e2c1a10ec8450e2620fc3e5821ca9df0c6c60b54e7975242145d654e39e5608647b750ad835e42b2a70c1b70ca125ce35c862d12e5537e5e28fef17bd533e0cc80c295932b248428aca843b206c10e8706a22b140c88a54c5a4f2082c5a954bb96d6267aa5bd2792a3d4ace2d5862d0c160f8415b8f0b24f20cb410592b2a95f49e478554a98a0e222aa53c0ab2a6151c636a9470a89753241a386d528965274a70477f845a1dfa56cc50515b134863618d20a94739bc219549d8daa526627482fca0d301e403a80a7016641a2a3cd2150ccd51c61a7812905f951b623b83e4a8cf02aca78544b82ea0c2c381543f87e6030aa19cc57186613dc62046678cd2199c0615429954e2abc55686931549504606e8174857f012c15f540d8a125852984cb1b0f9e2c5293dc62b24f53e1e2838a0c912b504498443cb8cc216c41e5844d112a5032237c46f1f0d509e1538363282722ac2cd54118a1213f4504540988e2476a56fc3a70835272e1ff8e2a9393272c28484fd1391272e56f850113952b3e5678aed15c613dc56c4eeb8532269a05cc0b92e113386775924c998b33841c68cc4893b1274a234431a5d210c2a03c6270c4219a492654058daa5dcc17b53f9a5ae0ddc8a5516587124a827edc2351fb602f4060866922c94fd60cc9012a7e7188c31285b707fd39b688b8e6ca3f316748fc53ada75a0c429f6c6510c4543f67a6807905ca43f401a53e78b3e17729e7c45519b13be677c84f90a0630e27c9c62f1f254f361c48e10a7970e34a08861ea25f15740614ceda25e33b29dfc4550b014eee2a89120a73f0f7c2cd46138b720b9430980791e99128e0ad854909460ff42a04fbd936e1702534d2fb24d51dee2db877b276d26b605680af0cdd184e172861b0c2602cc7de49918c5e45dc9cf8620930b17e4534497992f226144d684f7132133563628cd4a5534aa48224fbd8b6e3d347de866ea76f0fd48bb51158a0e297a538d11514e14bd610a8f5e9e374bd466c4e8f9e263c6c74753b38b624122885d10b06d14eb6b1082f2a7530a0c15c53a39eb204ec757400b8016188a9d0c0e12c894e7e14582349f4f3d347d3800b0b6e3ef27a6c6230c4a01ec1724f0b9e16085410b8f229e173d3410c8f0aa15b06dc32e42a59e0638fc11f8f4480c30a948568060a73b00ec01c8004a43f01d403d842a9c9f038c244446f8aca11bc2cd915306be393a7c3c6d10aca11bc1b28f870b353b0e7618ebf0ce63ada25bc59f096d3f0e2d68ead25991a2e1d981150d151fee3fd86e08b67487c2d98fc29c37386ca5f4a1b943614242838c80a72f202c3ef85bf271b1a6425a4891912259c29c5c4f911154e267f790850a5b041c296538380f201d41324c038636300a9c0d4291735458e31d916298fb563463e537f8a965b529bec32113a94dee5cc83231651286e50d850314414dce4f8850313ed4d9618f8bbea6a71a64a1a4ab386422aca5acc29716b14d3e14c8b2880b3193c02c8860a697045408985aca64b085c9924e4da29239340515297a9465c440f08afc9c2338443275159a52e2fb2728c5751ca1455606b906aa2a303049a54941818e2502349c5030d25036606c91549c47031c711447b81ae456207cc4bb01f102a623d80a886f30de48a84cf984da33e21c0c38121d51dfe3bf862285d30bfc174438380620e0a893c271224d3f2e03a8fcaa69702d44794941808a25024d4d6c113514d26066937aa28300ec8a04cdd893a337241bc293106d1cfe0a0873ea68f0354bc34205842a081234fc5150d3d4d0606d96d6919f09ec4675159887245628bfc21727713e46a7b8f90984f309c27c85071411309e5038501184d24b602883b486930d2c1a4892c98fb45fc63e533f978a0c6c618525d863a0c8c5c74a7794ee540a719ce3316020c745c14e33864638ca598d25d1662526299eca27063e27f299dcbcf063e3242296c3890a591b5e36b83370ae6539c4ef53379fde1624888924aa5bf4b7ca1f8ba2a5bf0c6496f5265a4ca303418d8b9ea66b14244e642bf84ae0afa727c1b71c9d44be8978cd30a0e2922999ca970a062a42996cbd30a0227f2237c46f09060d042b3965511554cae5f4850317894c9e870969a898f1444263532584da43da991c3a108654c6e1d4804f09954c66a899228a62f2f942818bc0a62750cc5d04cf786360c7c6074cdb99ee336a986c323063a2e2a675cceb0a0e29aa92bd47117853a7eb9f925696473a7c591502da5f22e2c18e8b0896272c4c816961b15f94c2661c850114194c1e586831d171d4bf68428bdea5f30c6c1918b1ca5db2a041918a98a5d703ccbb952db817a538a96bc9292296199c1ff526fa4f249ba965c08d085d44ae36a912aa5933e3cb2552c381fe0bda95dc04b009e05f295cc19d05f94ad601a85ad2a55337e1a6865f25e5296e52d8cdf0a1228fa959c00b12514ac6371883f0fbe1e4c957d40905a94a9e18d8aa681f303e4aef4ac5958a2a72541c32315054a9605e80ab0571236646c8a9ca4df49bc108515f815a03042444acfa2be2b3a94cc6b90b5657aa94bcb89064e2e72196d279065949de0d09308a4e7) (ReplayFast.packedGroup 6 0x1dfc104854b0d7624f45b48b22841308242588323168112c6104947d06462d441c685c710221f94258850713d108265508bc916222ee41c692b710221f9410484b1871a57b444542098a0e280202ac77f0d7e1d9c10483230962015453c8b3d063643ec58a859d28ba12aca5f81470ed50156258832300aa29fc87689bf2b0a142477c405589620c8c8398847100a20fc405831b03c61bfc2e38107071246a427a90ed00aa4c2458f4055ad921254355855323220cc48f5945d23be08cc0fe84c921020a4c02a816306d11dae59d91cf167112c60da83230962146c8e288b5150912c6839883f1016078c37f85c7020e12c2104c7670d7612a4839883f10161afc3bf8a5b14f6154c54e8a8f03c24adc9e18f990b42168c49e8bb5053254543239081041200fc9a2876a953b41cc4238805162e2a5c8768a9d138214243e74b178aa61aec839883f10164adc1c4893d0f065404839883f10164f0c0f0831d162e0a64a94908117ce073c0fe86d90662477a58bcb8f17a60b14255825317bd29ee3b3854b14b61aec49e851b16d222d492e4a5b8d7641cc423880515fe296c583855313aa142449e87cf1619296e0da851b238a22d45864767a0e620fc3bf81050ece0c8c52d832320e620fc3f9880b0d7e0c6c0f190fb0b8e1a6453d838d162a0b142559575167529ee58b945d0956051c2948b448ecf41cc41f880b0d7e2d0c3b38b6f151e29ec5484b6fa0e620fc18e87f310161afc0f092b71f321a645b7838d29e20b14255957517592dbe5c1945d0956051c2948bbc8ecf2d0c839883f10161d9c95b93c3063a2d543028b6929e20e345c14b69866247aca2e8153046241b49d694ed1e352d565d9838d17852d0e35f8aff1602222c28389d48eff0414aae81050efe2d541918b5516d22a645a181b50a36471445a8bf096d341cc9868323058a12ac5e0957529292d565848b6f169241145b492f9058a51742558147292a4ecc8e78b5496df2c2435f92f90956527ca4a477f820a1dfc5b790dd25da0c8c5a1d073108a1c4c5d88be51686386286ec1050aa6146c0da88b521d60c8c5f84b6fa0e620fc4058105261a0c8c16284ab178255d435e477f96de1dfc876940b16e1411628d88b5036a47145b8477f961241cc41f87df16921dfc5b489e12a3a4be42558b5e8eff2d245849073107e1f7c8228b7113c21dfc45a5045ab2a27843c38b549df311747e64e19a1da2fc25a1c299219d2b7e08686fe94f738641c689db0b8d1d9e839883f0fbe153c9768a5b06462a44547949704060e3427a9397116a0b443b34a5b901629e45398a7b11230e344484a33879a145467a489d871a171a3bfc7870a2a2d523b3c93d153912c61c4918a893b276c0f081e314650aee1a3889c820b180c082421d858a2c4a082c77f1c16087408283a729e60aea082c41b07560e6424e84b10efe382c305821d0c761ae490a85ab1d5a49bc86e9045020912c620d821d0efe1b743058766893b009c10ecadf0836296c705877f043a12749fc8b13242a0d1ca49449d893a2d0a10eca5b0daa1ae41d58399242a3ab42d586b50916182c3bf82b707c20e2470586e5107e1f7c77c93f924f212c4785821c9df3296c3bf889f1625296e3058e0b07564acc9548a5a820b041418c8ef8a553382c3bf92a916854ace316877f1c16182c1c486b90dca4acc990950aa977519c40147678c7608dc2dd83e107be0c047958f7d0ece3d64937d4c524dd4aa616285ab0d724a6495485ab0836485431682c52976073456b55138636543618c8b94a7ff18fc9ff54fb863630fa24ed2990b56485435c849d058e267a5a1c10506422d0aa7ad1a10c41539e31f8f8ca823083417e534b8d5e4d2cb6453ada52a22ac8784b4b8d5e2d2a9d0c6db2759424e2a9801b022a02da78dd45d02a612ac2c04d1d8afe589422a869095935744bb982f28eff106c1d38e0b0b56106c90a862d0d721b74564860b1a3a180c1d5839929f63ab478d84452c4657ac822877f2bbe296c9d082b92126504278dc3ab242a0e6475694fb0b561ae48b1920b1df20c745a14d1d8dba182c5648e0b0b56106c90a862d0d72180c1d583991d5a347478d877f208a111278dd4fb242a1b742228a5b067a4f142ba950c94b717e43608a5b0dba546c53a8b230c823baa68ec41b0dba382c56483ab242a0e6475685ab0d72482c2224ac98b56106c90a862d0c060eac1cc8ead1e364f8c8b1877f133e0cb456493c528e2199a564cf1b0c5a106c2d5860b0c06458c1d5921507323ab435c877f208a009c70583891a3a1b7c41f94e70fbe0c6c5644f1b88360eac90a83991d5a18b4301860b1c1616ac35c94fb29ea588c15c95031e360cf436a92d70d6a519c93c949ca9eb106ca7d83990c06182ca818f1b067a4f1496b836929b6064c4014f1b883616ac3168f1b0182002c93c94f514e95436a6d8666a9f7485419891eb292708cc5694ad78416002a10ec21d15ad4e7e36d9493201d4b2619e93c52426159c964866686cb0cf436a8364988b0f849cf4ae58c5a3e02569c3ab0732127a564cc4529f5087641f87df15920874569908515c9539e41f87df2c5a539c10e92fcaa1720fc3ef8ac92a165614191821d14fd542e41f87df2c5a087454e55038d7218b499053619852043450542bb8aa60aec9a59360988b20fc3ef8c45043a))) (q (ReplayFast.packedGroup 6 0x1e221fad2551f610e6e31783af14da18bc1cd83f50851463e2aa809127ad420604a855523d242040bc518b8aaa02449e44009a1de0022897c157062944a635782e502b246fa88ad3cf0c4143ee1fa80348c9f286c18f8bbe80b30254317855500b2218432791e902f208a411693fd01ea0af495592e7086533de67b93129f9718bc2aa93dd1f95338e88a8ce2a1bb0e2470a508d87b617fa843c62f07e61124214508181ea577a831cf651d35222e4459130a0970f841f19148a08b20d469b46358c6a3f727c3d0ef1f0d409e1fb862f011611e49b44fcb87ee4e4a7c8d51b06462efe9b985070a122efa7c3c62f24561884118943e867f03cca9c411f867e0a9c08f4f6580664fc278dd5a1066530aea068f8718550cfe0da929520da156c994833e9d57199cb324e9f83b20c9441685c09d33211c40287ce94db3a6424f43f183e601521a4ca6d259d024e8e9851b07e10236317822f0e62024c0468b4100ea395c7c8944d0692199c1f986249d3308cc7c84e1981260e949604e078c7e59a266ed31127fe149a043c3f70292134c357808687e318bc24b915b074246fc0cc83f098b3381c3be4b79835e53825a8c2cb16a12dbe2b3866725e6159491f4b6b8a1e47e496644b5871a12d2418c5670caa45cc66f883096d3084c4d34b6797da2f243498bb895b713e456d41cfa0c6073a5a8c5b916d52b7e10b8ade954f18b45534b45859251c25a1c6bb27752d062db93b6906318dc41845438a86166a59ec33d22552c5e94791ca91271b548f7411fa52a224a02dc28300b5021e043811e9623061c8254adf88724ee2553c0c1210d2a7636390c684ef034413b409f93a2027a542c5671ced1dae318915d2db23e3a3b3c17902fa03d4b0e44b18a46376a207c5030f9d01560828055065f20949e286dd0cc21842104c48124f5015619784b10412103c02a8a7b120a3d9418d8c590d2630d2207c4b1065e082402a8cb9081e569418d8c25156e30d40f185f709f20b4480244b1865e082402a810514f64802197c055120a0154542832f09620824082876b0ece53bc18d8a9d28511d9e082863120e62114389883f0f961afc3c08b3d06364cfca148707219e43ec31f82930b3a099c3b386208ed70154542832f0962082408292210ed60c6c60f476b8c6241cc4228713107e1f2c8468707219e18fc32082930636316c3b58266950b015453dc631270a1cc49f18075011e222c199914d0d620b940ab9218865f015465c8209081e29ec02a8a85065d2a76839883f0636078c56f8a04950b56940da9073107e1e0418d8aa7140e078c37f813d1ae929ee207820900aa041431893e314f60a9c2ac831b0d7e30b48f88a0e8ab34a542ac912e881f015494a95a50d4e1a8c20744b180aa383402a82090c6e2a7425882af20e620f47c58a8516222c5ca774b11a0e620f47c5883f0f020c6c5888a06950b01541048a85153a12c4ade8b3da0e620fc3c095fe9623142458a4a9da1da0154258863704122a141579073107a3e2c0828e9f162a4882476cdcd04323672258c4b100a922460a4914d07fd1e0640588908eff078cb2b432f8d7e0cbca778507021a0c6c95881e315490826104810517ea2ee402a86311f022f241c68a010a0e3852207c63127c64e14398914d1f96222a104c77f16220154104840f120a2ebc476863120e620fc3f983530f022ea45c08e09175633745d6924b060a4d5a207c0550c621dfc58882091f02103a482c6bb116b154c42f488b845e134c1899665089e3a62207d073108a1c4c35f8905081e0a4c8678a9c881f41cc41f880b108a1c4c48288b50c621f7c3e586bf04c2099c03e840f07ce222c31f87071539222e44591af24f1103e8e8840f071a2efa45ac59f29aa187c22e8bbe91172414445869323a2463c5e1488b977e2f9c10185b12dd22f323bfcb1100aa08244458cb90efd222e02a92950a9e06d458886bf176a18c4ad286a314f60a4c4d3863f0c82188c59e8bb28eff4a542a781b50d7e18c4ad286a30efe22d427a888b14f60a4c4d3863f0c82188c5e18b3d849a5b640bc81991f1d2c7e318822f23ca5134877800a9623015454282af0c6e41cc41e8f8b1c1a2c445d48baf162f140c58ad31128c63f32588c0550412383481382af150a18dc9f1929f0d7e2a743498a9113e21424588865103560cec1b44b118d2218141f194ae953b2efca5489f6950b0abc53dd06d14f30c949ab4a5b8c7e59923c0d073108a1c4c35f9385045e0a4c3c09385052608bc83988450e261afc48289a703fe433c3208be6920b2fa43498bc48f032ed40ff89a70c822eca3bfcbc5295227f2104c055020a41cc41f88450f961c4c5d882090d76154c65c8be50c6224f45f890cf08ba1c1c14994d50c7e099c5f7876ba35e1d9e03e83e723a108260828bb1120a41cc41f87df06a62f041048be5262e38245e7876717b618c466e4767a39a3f342019084841304145e09073108a1c4c36e81b50a9e08245f888b509ea18c4ad293e30d421a8c28a8bcf27b6041c0bb861107b60664b6c81ff1d561e02258c2af2709082694a81b50c6e12048f393e311de476a02ac0550efe1d9ca3e820909620c8c5b6947516f22c8c162945d028e12ac5b393b32aed1d9e3bf805504122a8489484b117da51d45fd8b23058a51740a384ab17c64eccab944b180aa) (q (ReplayFast.packedGroup 6 0x5ac0b489a902ca0ec421a832b1e1a3cfc79a8e3d1dd209e4340432b886a0d4c579832b1c6a3cc4266853509de3ccc4508f2e86571334338835304fa193419581851c5a3b8c29a84ef1dca2284770464d84fa10d43ce87a50f461c9c3d3864d0e723c1c7188edb257e14d42028f088e7309f421a85d91e7201cc39c84ef1dc11ce60c2873901ae032471c83d91c6d2bce7388e73000a398c13e868180e6061406491ac89cb182c004c00905d2139435c861087630ec4b5d44e589ca1a043794789a57607c2340c00905d218b430845fb86620b149d08788801313948f582c51e2256aca2e8331001217ec34086ed0d7246bc57981f321de0154a6d903315a703942174681ab5617ec27291ed03e6448402a4617822a22a22fdc33128ba56ac57984ab2dbe47ac11885fb20da0ae49d695828bf70cc4a2e95ab15e600242d882c51e2217ec31780071f0e536c0458127255517ee17495ab095613948f585fb0c2a1bcc7c086b90d0117eeb6f82e9001212ac2d882c52b5638ac34092cd0aed002625584e523d608c41628f112b56517419882e90c2e17ec15c86f315e61aec35c80c303e6002402a906d0d034f3c9eb83b10d020c8c5b98b4f167e54fc5b24681976e2f1c5f0953f17e50ec61d896b929862c3a2fdd1eb0c2e12ac27291eb28ba0cc437986bb015e055ca6d81b1206603940be94152bbe1a02272c4ab06625174ad591eb04660b14788816b02d205941b494ed09ca16ac37796390de20b142fd901507fe180c2ea8cd92896224a2fdcad308351396198945d02ca0da4ad586f10dde568ca76963924d20a4c7c082e902ae2bcc0a382c503e601549f786d90b625b7c35a9611235e18fc2f485e72dd64b5427283e50712562433b8829101617ec5f98b0f256e2a7a2fdc32316e62d942fd94c325654fbe1748610a7af2a1c54f53cfa79e4f5a95ac52307c92bce95293ee87632bccb5c8b72873b0d1ca6594c902ae0ec4119839c8b5b1ae495a439d8c7216b41ce849ea8e3068cae9436585fe0d92a31c1d900a9477e16294b723bd515e7b28890a89b1a6c3c24af195e25132a08c6b30d565042a26ccad15820a645975445962650fe0f781ed006950a6367830099c74e740314a7199c629c2a06cebb025d50264e1831b1381040635a8fbb02023f3aa02c1372dfd4ffe136821326b54fe620493f08b97172c9e053f18e5e1f6c39487b120a20dbc3e189470722175c338965e99f306f41098cf904da08029f6c0f322323a6a9f1c9db034647be8f79711173e077c5974b49969251fc5e0419b8336015a2d9d3d50b654f7e03a807b085d4f7635d91f723854f6e30581f2a3af13f4a22488b866e222a82bd2190d620522417d14b154e49323a2c6a70629135624686c509ee415c8eb87eb10aa215c42d87df0fd220144dc84d50b12011c41783b90e891cce27b848d0e654c8e23a932295b32b6457653d793fe2fac2828bc6a787155c9e18bbea79f0c8ca8d53c38aae4f0a9e4c31b18554f0e18d8323185656acb3e53bb89d213c47dd53979e0a561c9b15227ad9e09742bd4fa99f521f0a66ec83f107a1fcc7c58cdc95af032c874432da4f22b5c1964f05886e100c4274ea18612489a72cc03f00c65bfc0678eee882f18cc7dd4415882a105a4f2d3bb13ca27624c5c98b1e0a086410b8ea0935b4bec4d693df0cdd10b60a0842d02763962730c0bd272d395672a8e6093cb0a7414b89e4969b2d3414e8299164d2d365a68297190d4eee14c8297144d262e78284d113154ee61f293b788a255029cbc0ab05794e4e1148264a69f096415b4b5996b24d3c64a50c38182430a5bdcb7b017a4dca974d2e907fd4dce07082bc9d3b0a0c7f54b59853a2d62746ce6702663a72741ce8d1d054c5e224866ea31b1b5419e8ac89fef1524b064f4380da3d0a25cc6ab23190de625c837907c9232646484c48e6f115439b4af195e20a5c7fb4af195020a6c57849cf89ea380c22249bf939e26fc14d89c4a54316bc98b92a0a6d3147c8005329ac1e57bc7f545d5a4f2583c18743b18762106a2d7c63b0b5e07b42ea53178d5e3e5c4544ff59fea3fba989c6b72b514b0e96186b4a61b42048a453098b56002a97cc3891c2d406680c9271051e3faa4cac587132a5002976c1c506594b9e5cf81a313f1212e108863310953e9eb118fa6a39707148e552b38cf64e94413955919dd4aa68a480a307120f9ca914a8786462a1c18d95ab156925de0f18976a22f0a7414b8b0c982b305480c927105ee02f40974787a81e1e1a47dc6b3058e488c1fa45e38bc623ea73fc005222e090c73f5297867604b417941e583ca26fc0f189d4a52b00bc1639404a51f408c4048f8b28010ba6162833105d25172946d2130af149be288923f07e946d62a98115236a5b2292ac3f3085148fe08a83a92d9148aeb10960ca4430e9404892c0a31b1abc359918c9497292c587831d1721292e1918a4aa3af475c82b4cb5996a0c7c5fc4cb7996e0c7c5fe4cef999a0e346775201858a0d1c8f151158c5e0fdc88a41e583ca554215dc6d5057547e6aba948aa3e31afca2b45b3858a16ca8f7c5bb252d474e877922aa39b18ac9f647ad8f5a008a849c08f2125472eaf792750d2147163289408a35301dc03c8075251a0992331d6e70c4e198cb084fb18d4e568a236d27b0d0e067c23647898662) (ReplayFast.packedGroup 6 0x72491240db9e9e029c05780ad00423bb44c08f4704de000471f803900da133406c80c509be13847a98eaf0316003439d90b502661efc98a8e791cb6072407b8fcf1ea900867a78185000238fc0fa8f570072053c7ac85850bda1c7c3b09112800307d47ab80c501ba036c7a38eed06b206140a78f590042040c00081a8829f137c71a8f52820716140a190d10bd903660fa8f57018a053c7ac82451c7e037406d8f471dda16140a180d909da040c17885ed1e9e1c7c1ac81852d3913b66d2843b087210dc7ad8f531eaa139c27692dc85e303641228e3f19963d44026814f1eb2036c776814303ea3d5c2c280dd1e8e03146d281030bda344439186710ce61f6c7ad8463228a1004936928a820703642668ccb1ea2091471f80db1dda07d47ab80a71b4a00ec01e8e791e0638dc7a996a11d5e13c427493ec81b3053c7ac82451c7e036c776814303ea3d5c2c280dd1e8e031471b8f530872040c7ad82710ce6036468887d3000200ec4038e790302059c766410383ea3d5c71b8f530872091471f814f1eb2036c776814301ba3d1c08185ed216200040d482f11e9d06a60a18185268e06a2081c1f51eae091471f814f1eb2036c77681430b0a03747a380c50e3e1d8417881031e9d0bc6057870105e2150c0a84e3788f2332e0a78f59048a38fc06d8eed028607d47ab858501ba3d1c2438e590e461f6c06c8f051eb63d541be93a7136f179c8c04245829e3d640fa8f570156332c7a88245274605049018e791ea613bc02b424599963d4412280a7015e02b44db8eed13023d1c0fa8f57205249fc38c8723047a1eac3ed8f4521be3d6c30e903b1ea9332e12280a7015e02b44db8eed13023d1c71b8ccb24fd38f621b8f549c6f091405380af015a26dc7768981029e3d640fa8f57015636949d181411cf2015c07984f109d2446474d8614848b029c05780ad136e3bb44c08f4703ea3d5c200840508123d547a883772d4e38dc12288349c6f053c7ac80a71b4a4e8c0a08e7900a238dc07982e49c6f02ac053805101e65032664cda50de526de01c814f1eb207d47ab85850bda050c38d871f0e4e1d8472e8ecd136e3d4471b8b738802101471e49b7829e3d6401c85ed0e361c9c0fa913f1ead053e6648e3f03ea3d5c1ed8f53015e02b4053814f1dda26045b98615196a076405380af015a3bb44c08f4703ea3d5c01c836f1c5a1ca439790510f621f6c81a87c30722437c36493e7136e408a716c0391c6d18567a38f030c2a42249af4b73999238fc0fa8e2d1ead053e71f803903ea3d5c21c80c503422dcc71a8c630e521d543af87d722fa3d440a784631cba10042028e4d9d9a38f6b558f54829f07d47ab80c50b06519c2928e37080a3d5429e8ecd0302069418c814e9c6f03140404e35899a1384b508eae99930f6c06d8c63196a121e06d8eed01ba3d1c0fa8f571ea610e4062803f201a018c2eb87190e461c743d587db090e19c43398f5b228a3d3c0c29785207633247a2448783ea3d5c3da9035099a036c77680dd1e8e10e4062968508ce3d542c185911d9a01bc0c0805d21d2121a631cc631dd938c61ed8f529c5b102465a4ccb846e090c11e8f031e8a014c9cc4cb587c23d425b9c039034207d47ab80ab20a21c7481485ed164204f47ac8e7901e6015c266903512b63d4230ad3152ede3c0a243c6151eb511e61ea8f5083eb031406f8e3f007232d403184791eb6037c0718eed090e06140fa8f4e890f1c6c39384791eb6037c71f80e51e8e121c711861495af08f430ac61d1e89121e7aa8b730e321ed438e84791eb6037c71f806d01c63bb40728f47015610f472d969b268e2b5c26685d71e9e3d148a287010c2a121c68e4cc98c3a3d5265ac0e31dda050c5fc4c63964204f427092eb1cf111e623c8bf987c63d6223cc0e501be38fc0718eed007217b438e8f4708f23b340c092f108822dce1ec8f5288f31c6c393871916e63d440728f4704e2037c71f803900da038c77680c508f24d1c4038f4f03063abc04084071eaa14f40af8e2306163d1223cc441087e3d4c7aa847925c92dce0728f4704e2037c71f803900da038c77680c51b4a0f447a9844107ba3d642f687190e364d1c40387271e9e06040c18ecd1d5e2dcc8818f0296e703ec05396210db60bac9dd8fe08eb7138475741a98fa61d6c068858503520a749cd45f3836a025431e854d264642042f94b65836241d2471c62f07ee409c7ee8f9f0c42189caed880282730254960815907ee18f43be913d0c4a1abc35886a30d5208a48df88e31fc204e259fc6a30ef905660ac84a5237d2bce0c981b894df45241c493a48cdf51e433748e391c6028a52fd3c1136645b48c78896902b205465a49a98c7a39bc8c58e4c931717143f2938c902b0024631831b17f11e9e06790308f4b3d7c10b8f728f4717a414792708f3b262c785452d891e4d6441f87df0fe65be42968fc88e7328d4537845d14bd1a0629e967e89b3111c26c464d8d822054a3245fb9cfe39b22eac07122d114d6292857682d333246659401199900268f58169001208c41628f1128ba0cc40a9844d06573f8c0d880c282d300241628f1128ba0cc40a981690cae194445794da82d347ac11982c500123f942ea83310bf618aca2e81572b5613940f98f1105d20c0c1a986210d461aa47ee82e50de60bf48ef8055006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f449e427f80b60004221848907be13d44dd83ff2c223e9401884c31ea609fc26684d12ee63aba13fc1731c7e3d4c7a880430d063d6c81484410e321ed48ab405b80b60e8462189bb092a11a42bc819f033a0bca122ce471d99052e26880dbae1a40a202dc4010952010c25f8f51007e016c1eb8f5300461ecc391902902da38fa02dcf511dda033c01f804307ae018c7a9871b0eca008a021c05b1eae036c77685951b4a000406d8eed00b63d5c13f8e3f048a4e8c0c78f59028239e40218f4707224d4407981b902c20d4c76683c31e9e052c8a88f451c9e3e848ad8f5b246a3c0c98a83168787036c77682451eb2050473c80012746063c0b0816f0372016c7ab8339067a4044b138fa2872305bc3444043848a3d640a08e7901b63bb49d1818f00b63d5c0008da50086120434681b9232a47ca021c04300b63d5c06d83838b2a3bb2021c0db1dda09149d18f59028239e49a880f3031e09fc71f80c700b63d5c000919502c23d3c7669151130e393c7a2915b008648d47814307846e090c9ed8f0284ff036c776816d1cf205047ac824580b60f8c7ab405b80b6036c776800102da05c473c813302823abc7ac818f048a06e40c790a109c203fc8c6922b0aed091602d80db1dda05b473c81410b263d620e4d0512331016e02d8f511c7e036c776803903923d649d181411cf24d4412284cd07060dd47aa88a11ea5091606d8eed00b63d440e48f59028239e49d193510db6133402880f31c7e00e41ea8f5311423d5403d8ead01f201ec0288da5098107d694090628393016c65a41a981e6256a081c0cd20ee020202dce3f08120e2422b80db1dda36940e4810300b607d2081c0db1dda06a420480cd1b4a016c1228237232e1cbc3ed884f08ca160c3388b7b054e036c7768237232e1c947a781a903563e3c13f827d020509fe7a780cd00da036c7768001100e062c0c48eaf1d9a113407d96211d82422c162962e848b036c7768da500b63d3c0d48409019a01b4000913f0e4a1cbc3d587db08ca19c415c92a504d209fc403818b031240ec7578ecd1eaa03ec8cd41f59e9e01dc03c807b29ee3b347a2842b060e248a0e4ce3f1e8e07d43d88f471c7e07240fac4090e521f143eb881d21be08f47ad8f450c3a5e5c7aa41c99e8e1024022838900da036c77690510e3a405c98a8219039239e402781f5048a3d4c1c8935109d6138c982439187b64e8a122ce7901b63bb41b78439077a40d41c886c9099a167c9a889b102c23abc40b8ecd030e449c9f341f59cf203a407980f51d5e4e8c7668187224e0f6c7a9836f08720ef481a83910d92258c7de93e68393036c776814102663d647578e3106de40d41c884cd0b764f0489241a98876040e7a48f5a81ef102446a40db8342050c6318f5881b342248cb40218a4a4d8a000c1a91d9a03dc7a880d900020084776810303ea3d5c06280db1cb200fc8be87190e3e4c7c71f87510ec203740d38f470b060d64a338f4f0a4a0bac0a680ef1d5d06a607b8f5101b2008477681030d621ab435981f51eae03140568da501b639648be871d1c7e0374243808901163d1c0e992e51e8a3d5421b90e8820706140c181031e9d03de0108eed03ea3d5c07b8eaf07c23d64122810189a25a8207ec8a51d9903de00080d901fa5dca06dc0210002036435886ad015636940128b208043000406c86b10d5a02ac6d280211ea2036c01283e12745036e0108f51014e02bc05689811e8e02ac4888e3f03ea3d5c06d84051eaa0ddc41a80d9015a029c11b8243047a3c0c7a281c900a6395c11a40dba0521c6c3938e2c804302bc05680ab122238fc0fa8f5722fa008476680ab015a02bc4888e3f03ea3d5c204806d014e26047a3800101b21ac435686b31b4a009475793a30266061c2c98e79224e519c07b8f5b07863d3c13780db046e090c11e8f031e8a072474d84a30469036e0fa8f57081201b48938f5b01b21ab405586b11b4a0094757803926921c447a997811ea9008605580ad015e244471f81f51eae102405389811e8e0004010881d24fe1c9406d87ab0b26519c2c8852509e1036e0d48f588043036435886ad0d6602b46d28237047a036a000c1f51eae13340108f5100025bfc38c871f0f6a1d0c3b090351ea6137c2778f591d5e04047238f4f1d9a5c040c58e7909da150e0b08eec89e34d8c7aa44ed8b0a444a178c76114a500060108f5101b207d47ab82f11ea610e427684e11eb20bac9018f4f000238fa276c4cd00423d440fa8f5705e23d4c81a87b70e4e02bc05580ad1642244471f84091c590bc626f84ef274500860fa8f57004210e4122c3d51ea5036e0e98f448043133406c81f51eae02ac01080db1eb2137c2708f531d5e09140a790d91dda17ac2c98e471d9a0c2475081b10ad63c5a122c0d9026639e407b895a81b7008406c84f501b60bac9d140db8042036406d810385d63aba06dc1f51eae036c7768183275e040606d8eed099a418206dc4cd01b202bc05580ad122238fc81487190e86036c7578e471d9a0c2475081b10ad650ea06dc2eb01b1008626680d90d621ab435981f51eae02bc05680a71b4a3d3c0008e3f00423bb44c08f4704de036c7ac81030312062c7668eaf09de3d4c0d490290e321ed44b38e5b06da3d543408101080218520d4c14102c239e2081c03900da036406290b5262a) (ReplayFast.packedGroup 6 0x3d448be873f17f23d5a0d3c00103123d3c2268999122e081a06ac3831eb1017600090110886003473c8755222201747a3898705062ba202ec00d1cf203b40c08755029a1494000901107223d6c02180d5034e0eec7ac805d07ae3d4a02ec18100de110402e43bb8b06104c7a8800d1cf203b42218043062e44d439e87b50af23f042668f530882455a1c8c043050a0a447a382f11e9d0e0e0068e79030225f47ab80cf0e7e3d44209852511490c5e0c0800d1cf203b475780cf22821cfc3aa8f51029a0c1e292841285e303548734295808606740c98eaf14a63bb2122d6ff21723c12040c3d91ead008601f85ec801b02047a880211c7e05b477681671d9a06040068583008600fc067905b034d02060108e3f02da3bb40b38ecd0302003404085830086033c0d3875f0e3a0914b5b8f02848b108c6d292268103008471f816d1dda059c7668181001a160c0218f5701ae069c3af871d00023694b5b8f032202568a02dc401083a38f42314021801a160c0108f5100b63bb404081a91ead02060408ecd00b63bb4122800c84ff0f747ac424580ee031c2c18043000240a438d871f0e4e1d840d381851e9e111c70f88e9040f3d147118f468103016c03e800d0a9e506a02dc03900423d44006804302c23b3402d8eaf26a2155c2ca8f570092100420296a71ea9016e01180430e3240a2011c04320710086063800d00423d6402d8eaf0b06010c8be8f570b323bb40118a5280b700847ac80f32141008e3af871d205100860108ecd001a160c021917d20523d5c38f87611cba0e0a010c0211d5e03cc0008195004610242038f571eaa404429e9013046252ca011c04500860122010c4f5008a00342c18043004213447a9802302c23bb4529875d0e4e0204200840725ca3d52011cecd001a380c0228043004602043928751275648c2011c045008610247ab85951dda20d419096a48043003427a8e03008a010c01187bb0e5600840408f530802101c7aa8fa50a4a4b947668187040d008e0068583008617ac3b08e4714a6150c766402186de01142c1804322f60eec72d8f57014211047aa85951eb63bb48ce823700262b5c7a3400d9b4a003401084150045012681480c722f1008e00680210886010c0008489004638fc3478f47060e20d2011c00d0042110c0114021801a00845fc4023809210940b98cc88043008c0108f511eaa0dc4006804307b23d4c21e805b1c7e40a420380db0e3213343d583eb088e06749b8405b9eaa00341ec8f53087a00847a88001004600fc039807502da059c7768ecd019e17b40c08719100e111c0ce82690185008e7aa800d1d5e0f8c1ec8f591ea613440108f51007e010c4a08e3f02da059c7768ecd094217b2010c3df001b00340108f5100a25c3c7578f5700b63d641228f5309a2008a122c02108f104863da87430776004409041a981ae010c01c90290e361c7c3938761010248dc72e84011c9900860108eed04fe3d5a010c38900b63d647ab800d008636942c281a91d5e06741f296ff1f82114427787190e3e14942bf87ab0ec24e5c7d680211eaa25e4766837d089614e472e85e11c7e012475641a99eae016c7ac858501ae010cb7f82f10e3d0086228859103323d54010857880b73d5c0d4805a829f43e481a405b80860f847a896ff0e461f6c38f87610e321d443a18eed01ae0034083800122fa38fc0b381731d9a01bc0c081a7029e4bac2918eaf00b6391cb568245147e5a147f441a99eae09fc7a88f5701a6010c0b681611c7e3b3401c90290e321c6c3a88727010248dc2008f5512b606a40748eaf030e5aa40a6427f808605b48be8e3e848b035c0218001007e5bfc98f87190e3e0d4c3b081a708b6201c1348295057a3d1a02dc74b2271008e02190d9020217ac7768e4702c23b32006c0231eb200347ab84a904fe09147a889bb07863d4c02d8317072238fa1e1c0432dfe1c8c3ed83c31e0a3d542258fa50bce10047ad843b109d0e46011824513763d4413f8f59001a3d5c254804307223d4cb7f871f0f5e142c1e1c5851dda11447d94391848a3d440118f59001a3d5c2548043206a1eec3d7850b0b0a05b4776424584fe008c7ac800d1eae12a402183a1072e0f547a982451c7e05b4776858500b62912122c04320521c7c39187610fb609142688eaf26a23bb42c28e5d08f63b3420286811ea9091602190290e3e1ebc38c874301b6142c7aa85851dda4d4434082451d5d09fe0118f59001a3d5c2548043099a09fc7a9811502261e0c1cb90d90f5e142c2c28eed02da38fc06d8f5500f640aa18bd035008a10243d6427f87aa1e0a02dc4d125d63aba011c00d1eae12a425f8f5100b61004021803f2dfe1c6c3b280231c61016e02d84bf1ea200347ab8043000214445168a450812117471f8a4902da012404b8875143a0c7c4f9405b897e3d440068f570952010c1ed8f5306de09fc01f805b2dfd09fe25f8f51081238fc0b68eed02ce3b340c084cd008600fcb7f931f0e321d449758eaf063248c20bfd6ff08060dc402dd3450e3500361ef827f1eaa05fc1f189bb00b600320bfcf5106e212a402194dd02e638fc0228407071e1ecc3919028801b3d647aa8043000215dc1ec8f53087a111c7da857925d61224776817f0fda3abc32a80cf1e8e13447ad8271001909fe02d80011b4a110c244827f1eb2)) (q (ReplayFast.packedGroup 6 0x13447ac800d1cf200ec0248f551ea60dcc21e804307c63d5c069805d00c5004e0068e791d5e01247aa8f53087a010c0098f5700423d4402d84d117f1016e023915700471eec3df85eb0e46221cb0c40219d5e004c7ab8f53004238fc0248f5500860f740a58f5880433abc0098f5700923d547a9843d001e3bb40068e79008636940b18ecd030e00847a3803b01a209fc268806302421c62010c04d1f36446a009c0491eaa003c77684051c7e058c76680d3001a39e4021803b00c6008c38c400f80923d54007843d086e3d4c7ab801307a23d42009c09900923d54007843f1eb63d640068e79007617b438f87610e361d940508435000212bc1b8838f080e0fa471f88a500ea3b340cc83910185003e02d8f5b001e3d3c0c280991eb201247aa8073001a39e4000803b019e17b4010871b0e3e09bc13a87270ec23d1c4018013052a066471f85851d9a09347ab873f223a3d42009c185001a39e40218011270e0bc40d282371e8e0d4c009405b801e3d3c13e818501323d640248f5500e6003473c803b019e008680d85ec801f02647ac80491eaa003473c8001033e016c22389391e8a003c7a88047095e0dc406780210e321c6c38e87ab0eca0e3c2038e3f00ea23bc7ad85d5272206040c185251d9a3abc1a2815e801f033c0068e790076067c000805b088e24e47a280991eb217b438d8727001e38fc03f8e23046e3d1c14190a4801f1c6c81287190ef2003473c803b033e000422389391e8a010c03a911d11de136411b8f5b04d21e84111800f212d016e04c8f5900923d540068e79008600047ab801101ae161471f807511de3d6c01d82450bda34447a887190e4619cc02687790fb63d1c02d809724b60afc11b8f451e0606fc3d040cd909a4d1c3c5409987c20f8c7a880491eaa03347a98373087a010c04c8f56819b01247aa804307a63d441b883d71eae10dc04cc4032dfe017638c87ab07d901260248e3f01d60042024c099089a03ac7ab80cd1dda01747a88049001a39e407e84cd09be13847a98eaf0872455c7df91a681fb0334776800d1cf2040c7a98fa525ca149407e410381d63d5c21c805d1ea20dbc0668eed01ae003473c804707ce010cb7f900d0e321ed43a890350d92040c2c185911d9a01bc07681811076053488887051f0a124416185a71071040e02180eb1eae01747a896ff0e3e1d8421c80cd1dda035c03d8001052a030c13481031d9a14f434085810062007c1c2866727ea479404b410380de06043d340eb87c60122066c04907c6033206ac07b0ca103360248f571c62010c02e8f512dfe1c8c3ed87190f6a1c7406980d5019a38fc02480010f8603ac75791250192063c00d8ecd00de040c0c48f4f089a17d41a6926a820710e403d800120aa09a4061844f1eb6175432182711e8a251c7a3840124b503ae21c804901aa010c02e8f512dfe1c7406980010b2616442fa8ecd04d201bc0c3905481ab01747a8804301aa1c64b7f40d5899a01747a880490f6a40d426f8f52819b033403e8049018e137c266805d1ea201240068e7900863d4c67187190f6a1d0c8ab80a12c321d6a066c05d040e0a8402440c981f6449202ec3e1009301740248e3f0133108420f8cc880bb11340068e7901923b3407680491c7e3d640218001019a3d4402e8097003e44d439f83ff0e7a0264292914280bb03347a880491c7e0174776817101a901760068e791eb2032476680ed008644d43a08181103e3d5c02e819d062d03566d2885e819b012471f80011b4a0754299885e819303247ab8f59009238fc226853d25ee3d440068e79095e011c0668eaf02c63bb42c29154819b066429e844d00f6000407d815f058a0d1484540c99b4a00040248e3f083201ec29e81990d0200c400f85b72026025c31891e50af6199c83340499eb2003473c8043000201f402080491dda03240088443019a3b3429e8199082640447a884af01aa3abc075906b10ca160c20092ef0b221b4c83d40d58a7a4de40af823123564bbc10f915e819b0124776800d1cf200447ac80ed03020c5c0ce805d0e82234c06a8f510eba104c3a9891a80bb1d7c02e40499eb201ec0068e790086031c81480491d9a1cfc0d38011060e3d42024c0431eb201247a990290e3e1ebc38d87650e321ed40068e790a7a00442098fb51ea21334257836f22ae4ec4286839308821932024c37d08290046066800d1cf200440768ecd1eae01040218b73009103de2e981f88023003473c804100860334814871b204a04442548835046e0124200801101ee014c0fc85cd02063d1c11e909b1e89040e31680012c8903de11b807d00020e0cace82a4819b3d5c7a8804322f900467ab80cd001a39e4020804307763d640818f51095e44fc07b872900220892081c6711eae003473c804103523d542028437020506a61dd8f591eae0dd4776858503510dd61f58375082b01ec0068e790082010c814804908023e943408525034e3b321f5c3bb1eb219c47ab80cd001a39e4020807d00863d4c21c8103080210147aa807b06ee0fac77686812d4e3b3429281a719c50fae21c800d1cf2010408184051eaa1004021858520ba1f643b08e5d0d023b321e1c4390812040a1ddcf57008645f465a43839e06010c7a393152b21069e0068e7901da1c6438d87510e4e069c0a64207801a39e476680c70086) (q (ReplayFast.packedGroup 6 0x76ea6389ee83ab4efc86486908353159c66f8900834f405484d93bc834b587c821417fa02a0ffa0b8c6db2b8d0566a5c8af516ea077c5fa401183ca0042088d0ef2cd104062a996d48133056496f8159260e026431686b92b4604445f4810106a62f1448793c5067a484c33489df1c1215d45e9410182b24c1c5ff80990d72569408041598132009c00494fe820302642d5862d02022f7c0888bc5265605347ff414ba15e041209cc5ab029207b40f7928707fa00d2080c54920de026609c810117462fc404c8bd302222f1427c9359107e1f7ca298bb517be0c842968b0c820302645e98111178a0d4c0808e0917d104e60888bc501322f4c27c8bf126b220fc3ef945311c62ed2080c09917a604445e284f917e24d6441f87df28a62ed42a685f3036a2c340808bdf0956497204cc09917d22fc40888bc50dba04e401189fd0a0e21dc3728bb5107e1f7c3f9855702b104e60888bc513fa21dc5da81b51d45026609c8111178a140c5f88bf728ca1a4c41f8847176a1f7c4028099020e4fac8ba94de8133052c5f88111178a1a4c5da8bf728ca20fc3f987df0a0600245c7831d161a02645ff856b02b3025c5ef409982222f1428181590712026497e414b97e22fdca32883f0fe61f7c0888bc50d262ed42818ba302960c84586815907124bf488a86a3017505660888bc50a0605620a5cba302222f143498bb517ee519441f87f30fbe140c2b592fd07120c840ac8b0c8273052c0888bc50a062fc434986e5176a20fc3ef85b102e20e2497e8869027105c60888bc50a062fc4372883f0fe61f7c36e8693176a008c0acc097012a4b045ef414b82222f142818bf10d261b945da814b0712211c4028111178a140c31796df0b622ffc0a68fd517bd05362478cdc829704445e285031c2a2fc209ccc5917fd04460888ae517e104462a98b430d7604442dd805510be07ca090c6db092a154c35d85111ade48fc47d8113098104460888be9174627f40d185091dfd0446090932d02224ecc09084f50a96243c47d411182224dfc996812082232fdc0908bf125a20e24088412192e62fc40908bdf02722e8c0a5855b17fd052e0908bdf092e052c2ce859f17ee1b6492282c52b7d052e8b294588273002435d925d2b4a2c32090c54b0d7604e45ff8e0b17e23ffc0a5925d0241052e41f880b058a2dac1298bd28273152c5a1890f0272382c36a856724260cf4b26805513be07ca09ccba30d760c84090c85f1619046e24b815918b247dc17241118a1e4cb2087c47d2011040e361867f23ae115c1f38fd882031f7c3f98d0881fb0d1cb9c40f1864a0c9c49989ea81d708dc7f5831d13d60cdc07540ed863a27aa075cab313d9036e43689ff262218fc62c90d713f6500431a89fc8193141444740a1a44244a462c40998aaa46449a68138812f123c9c440818d821fec2ee405d877216942ed405b811e098a024c04926ca3202024d567168e56acb0040438a920c32011c2b703e653fc01080230646010c1808f1880870a6c14c8a8c8047008ca4794ff1fe2008453b81f3056e0c0478c829d13ca2bf459688bb0a12401408686e526ba3cac0858109107e168c2d083e32cae3ca422e8fd68047523c0108a7703e60adc011804306023c647958b4d0a0e2792021c02303e6523ca7f8ff1004229dc15b83011e323cac14e89e515fa140480290a716b1008e01094ff291e07cc28d84f50dca20fc53b82b728c214541808f19053a2d644f2968715f90086a7f91ef00420a7453b4021a3de0c7c53b8ff10042008c009851513b6523c7f8802109ea1b94423880523de14440f28e0512ed008601191ef29fe3fc4a478043002629dc0f088b3004254cc4d086c10d7e2c2ca5c8b131c36158424e4021a91e53fc7f88023008629dc0f080130092276c2b094b92486190431f8b310b625ba44ed91ef1fe253fca4781f3056e0082024cff114ee078401182b7291e53fc021801308ba2bfc8ad89770a060c047b74043863e47ba011d48f056e3fc40218022804317bc0104043a91e53fc7f886c31342269c21d86e1107e133415b830103ca18441f083db0bae3da47b5803d0b7a0dbc1de87b70f7e1c8cbb181e303c2077445887090236124c75b87712c4203c47684023860207942808f6e804329cc14e802113421b0c35f80130ac252e2010ca73053a175c01084f507c2146c18081e51ed22c047b5805f0bee10e47d4402194e622cc18081e5262a538c2808507041a004c5808fd107e9004e54981e1160500464f089f903be2732007cf211e3a0404752400d86d64ea41b34001800211e404c8f59001a39e401d800100923d5402184af02fe0202000c00d1cf200ec008800100923d547a98373001e3bb403980431b4a036c72d88231c7e1efc81281630e463b3403395e101da0344384810f1e8e076c88d8f0300963e6a008cf5701a601247aa80011ea6396c3df8723001a39e402195e0800313340078eed0026063c0089125019203fc2c9800f1dda000401181b880231334009801100365dca008c4cd001e3bb4009818f1b4a004401096210972008e8c68ff70aed00860078eed0026063c00084cd037200460078eed0026063c0068da50a9e1654097801107ca12e40188e3f11924d0488d84270769004e7578f5300923d540068e79008600ec00980231cb5004e0098eaf1ea6) (ReplayFast.packedGroup 6 0x20945f489a705260da4a6d911b0326200c94e408197ce09649e2863f0b3e1b044128a9717d2269c040821328e909665f39511108a1c4ca3a81d90dba0c5c1c4812104b202547088ffd17d109662dd89da8147028c5838009063a0932051d073107a3e2c41f87f30fbe1b7447f80090c0a16c40518bd904b2424c988863f271e44f4920425980922efc04b412197d62ebc12c8bed20e620fc3f9837d02420e0a12ccbaf0b7623fc19e93c500aa076c0ec81f328ea2f9c1c2887704b20d5a1c2d4db06d2064c335437d97d60df45f3946328e90df65f58bcd0d861b8441e8f8b175e4e2c02480092dbe0dc41268bed06fa2f6424888790df5048647f812087072fac1c1804881472fac83988450e2620fc5f4837d0092028c5d78383977e525a051c3f721ae3ddc051437d8c623bc21bac055296207da1b8c009039d0d5e7c08048862f4b445f5430d879a1aec2da8307892a49ba178c8fb0d690b0e2d5862d003e0ecc7cb92d708364934a0382bf81820ffa15dc02711590a965be8af685330a6414d8ac6854327944df424d9712042c3078c570c0a182c6298aad2dda3142085c10b18ae09343068c50849b042c62b8b892c16302c17f9369155a181c93e8049141a078c9f287871871042e5c4824d05422e242a98aad021635bcb6a810727d23142085c2a1155a28342a984a9171224d449b8c391f1220fc40582a5020e042c08482bb18a20c8c3c281e3163616742d185a12cae4f9431883891fae2c5cb6484012126198c02a81c709910aee2a98937074e0e7c9a596c902ba126ca1f81ce854b0a8455685530d762e249f48c511102073a150cc55052b01245c48a0d1856043437281cf107e21143ef84b30e261b34958838903b2384402a427f9d121ba474b42758aa256b2137cb89049b0c7c605423d818e48bc89d422393ce2c3c0868b4e83f3199c44b408d8a3e02340ed89050646279a0aec3ad020902360ae8009011a43b499e415da1da02348474103863e288a07ec82d1f31024e19181da811b023428d81db063628340049482811b13d407e808d15ca1b9441f880b03b60c6c04981db064624144f04093a046284418f80091449023627a86e503b2052c0ed808d063e0c8c18d8a2313c229ec507408d83b2076c0f180932812076c19188450e26002418f89d9270a023414990cf1431024e07e81f909ea29ac967883f1016024c533859f13a6076a049c4f503f203f453592cf0a2229340498e991469024e049810314a903f627a82230d861b7c42287130b6207e4338851b03b603f419189e90636285c8f2863f0cea2d0c39c40fd82ba5b7c07e422383f2144452681db06465b7c4ee82e12e71087e18f81da840f0c0415d41f98d7e13d436f883d1f165a2442388050a2207e443d871710a216247e6864706ae035c67880a50ec2407a0fcc4f50d7e1b7c41e8f8b040e19c4a00821f0dea024c51885b103f21b6450c924506320b14502421f89ea1afc36f883d1f16534c323863f280220fc3f982070446094c10f8a508447534c3238253145d087e97f85b1271e18bc36c908d041a49041f183ae840f13d477c41f98012146c10381f9211d081e00496dc83f313d407883c483db0c6c0ed41dd8ab6342c2b3852f2879076e07589f9044606be0d789f901d703ac07641af835e182c4fe41af835e18344ff40ffa95a0d1c162949d26da03fc89541af8d7204140f681dd177e27bc4fb80f19d321b92076c23d13fa03b44ff80db13f206bc07881f881db076c4e0823d13fa03b450040f181b627e408080f083bb04040fc40f183ba27e406d89ff047a27f450089c1040e181c4fd86c50c824c743a486f913aa226c07889ec840f07744fc80db13fe27c40d789ef071a08f44fe8a0113ee1174667821e83bb270411e89fd040e27b414e8a010c1a27fc0ee9242840f093452e8206849b081c27a823d13fa28044ff86bf177e077468584571fa5081e3068a0113fe1afc36f81af13fe08f410389fc83b718344fc41af847a27f411189f903b606bc50042458a3240020edc40113fe036c0ed89f8847b183c4ff80db0c1627e2111c40103b506be4e080ed8c0e29044fd40eb81b627fc075824c81b703b406d81af048a28020d7c6dd047a036e06d89fd104a2804839883d1f1606bc31f9310835f16ec06d89fd104a28048398847100a21ac8ed924723b6115c89e82af0c6221ac8f381a101c6162c91489f7045206bc23940db81b62804b6f93c513f618fc4e086c128ea2da432640db844621ac07690730c6209bc00489eb04ea27d406d89ef0d263a644f8812129f909d6839883d1f1620fc3f9931128024d5c31f89fb060a42dc8d740dba0e620f47c580da84df1b74137422393ee09fc36e827513de16ec1118055140207640f986bf249232e41c689f084ff09fc00489eb063a17cc4ea427f8dba09d61268a0104df08f4076425389fa19fc7f9849108b611845888d2081d70bfc075860724fa0cf48c692952bdd03ae2dd822313de03ac98989d4849b27b49be8245a4025ce2076cab313da275400480ec847b27fc4f680f126ad0896b1188cc8447088c4358364844727e420089ff00aa0764a3a96df13f5087e30389fa83f307e44f986c313de27dca808e990dbd081e4f78847100a07e44fb87cf2a0204045df41f9820a1ae40f6c5d12b450776320860313f5)))) (q (q (ReplayFast.packedGroup 6 0xcc80a81270c06485a093c42707560f1c1c38575006610ec1d583c7070e40542ba860b0c1a1b5421f87032b5a18741f288d1024e4a7221fc4e12b1d10ee9e2861d03e2484c35c8f8f0c76098c88d8368884f1ae4af586d51d5a00d435a81c529310eae1d583991d5a10ec2b583a30daa1ae430185c90b9e109c35a443b868e1ae42e495eb07320cf43069445074604146094427ad4e3b9c1d6442580a60f92210c47124f510660d58368882b42441b544139a861bca208d3f9232d10160e2914687db0ccc18841358bf638ec09a884287d71adc36593b687d3181c8c043d383b60ede18d8014827f078c1c682d50f2a1e5c407898a81273c2c09f809286eb0c8c4f1430d863630f2178d3c124690b4e1c6953d0969094e27b94010c82265442a845d101613541699022840713fc54e41c3922e21720c0d451123d047e36a94cb068e53240cc94bb0e0502a636a8f930aca153423a86ed27be047c0c0856703861844056846d07c2037405441c38dda070c30841818a9a11d471291530aca060437693df0c22070c05680e108d9070e32e80c30e060a0c3484181a2ce184208fc6b71f25024e4c68219042e39aa046c2851d390176191808080831bc4a504015878a0054507800703b6078c049818109ea1adc318886d26423e045028a0b2a7e281a00ac0150c02001a00ac007142200543078a12802b010450b86410d8a060427a811f049a001c437940110aa215c42c885b0fbe1fa440c8713100a1c1c0468519140e28244dc8589091a3f2402e9661008e1fac4b187710bba070c00a4181800e087c8008a02823f001c35b81db0646153c42f89d68083010412680070a42010412681db2e720c8c08f89d68083001c30780931426080c50880070d6e08dc31895a926423e045028a0b140e1174247860d141e0f142cf861f071a4f2c404881110161fc43e88805105210441ee80412496162c0c0914e8407181c003c3d314260a5450b8a1507d60fb431f8641142216c436c9737000e281c1018a0b0efa491416383748407001c1298a06800f0f4c5098295142e0fb43208a110b6218fc1f58a0f07d220fc3f987df061a282450a8203140a1df40038a0b07ce461a129ca1507d220f47c58295142e401c19283d314260fb43208a110b62191c31f87e7107e1fcc1868a090d7e21c42488253049a023417883b708090bc62a586bb0db20bc2202c8a9011a0ea430b9188876f52f41db941087db28541f48295142e20f47c5931087d70fa441e8f8b07a6284c14a8a170c06500450843d79c1609321e9c60b01265cdc50783d307d220fc3ef830d1412285465c8a07040617cc50243d3ae6e0abc31b83e9107a3e2c1868295142e285412688951629024e04989d6861b0c3450783d707d2211438983d3140a0c345078295142e0fac12687070c82180c50843eb861a382c50743e9852a285c8398a1487a70c3450785ab22b6281c31c8295142e2854839814d18b2282a186ca15052a285c0ed832313ae41cc41f83d3140a1e0450385530d76285414a8a1720e621143898871197224f41268a1308ba1c1ca6a863f061a28421e9d739142a0a5450b81db0646275c839883f22b6025431e81db1016281c1e281e30dfe12b408394352c6e093214aca1507a60a5450781db10e20c8cb9c89d7278a0cf4909857513be0f1433681e328ea284214aca1503b60a54420832313ae241c1f48c2b0dc90f7614e90ce852b0a5450988252e710a5650a882b07a6076ca638a0506465ce44eb93c50ac2241c31f870705290f4e0ed83d3141e0f741f4c32327a6275a1eeca15112a09341e98a0f1412163ca638a051d320f5e3058a1287a728540ed83d303b60c8c48289d687a728243618a07184e1234371883f0fbe080c502832313ae025431e852d286a282c2ad824c87a3076c0f183c583b60c6c4e1831f0012271202ec6c900b90f0e3189392874f0e9c950439f8d520e7a1ddc97b2399061e0c396ac877302645fe43b39e221b5a1d7d64329450eb6359949c873f1a8c5a5439385b252da1c8c5b10c250e0e02283c286fb14847d64365958a002446c4317807a25ac9ff42598102048618d824c8103084c5f5835704b204840408be4824304843058be884b304843028be8842704843078be8824304845f3860701450486090885906ae23fc051836504b104861be80a397d619c41ab83172b56084c5f396df17da180c5f280a30241084e1ab85d70d8202041098be486fb21b41be860d17c90df65d7880f06ae4da4303804914722f9a1abd431070a2ebc1c8804906fa2f941c6835717ce16c418b838317d22e748f281490c7e0f9c54b829d0cee4e9441481d90f9655b43984391920a0c5a04bc7df0fe6025a1c2c35717ce0e1431f866507062fa45ce83172862531c04a8059045e2f9454b901d03b20a749fe8a6e870b0d5c5f383172cd250c21c1c31706ae2f9c32c943086af0c5c1c88be90c6e0e141ab8beb17da0e0c7c6863f28620c5c47f82c5045e438c8f2921917ca1abc35186a928ea07641328157011e13021c8c5d7070a0d5c5f59511107a3e2c5f6838327a10e161ab8bed0c1e2fa45ce8a972d1e0e0e18b8325126645621bec317004e50c21abc317240250c218bc3712919084e370883d1f162fa45f3821304b350045f64213a78a18fc19e86b9049a1b04b09863b1102) (q (ReplayFast.packedGroup 6 0x1194238c31d1161119641f87cb00e601b49e9808123a2531c4754463907e10a4004862d06361f2c35c94c72b4624848ec824c8853240c18d80091275084e47288fd085225940388463107a3e2c232896d08fa24cc1928f8d27a2084a232d20108f9118e03886e520e61b844b686c312a2158448289590a062532214c8e50852153c035862b064622ec42f8fb10d465c8423e90432262478c0448344885301c4214895d00ba22ec472831b123a0b1492991e314f225b2214c8e50636247401388fc87eb146c1fa42139c0e0ac2038c0710426244a184c8731145084e1098071063e25a2038c213085201c20b5c10d009101c6038816b064223f4458416b80e223f4472407188c621b4232816b0d6e11e403886cb089a4ba4117847106123f7a038c47902d601c2238c731004e599430c945680e301bc036807125de11c223cc16b00da01cc038822f1c8911c61178e2888cb010c231416b82d6118e78f88e506970c6446f425592760c6c481416b84aa05ac044808f00d609be90c822f059a0c4c1a581f884ab05ac1cd82550c6e5a0c706826f08f21ff423e8319124e3814437425582d6025412a846308ca09bc039806d08f21f24238446582d60224047806b243218c411782cd1e9a23bc189446388ca0e6e162921884ab05ac23d80950a92121c12a89650086118a144c19f1f71095604a806f00e2010c23e825507363b3c76b82892c690e6e22e839a84ab025412a845d12ea0c9c49042558d6e01bc0388ecf04aa4c82243c8d1294e589a23ec91d0636239223dc04304dd11c68e8847088f311e44a98319125d11e63f8806f00e614aa239c391029111c61cd894a88db0c7c48c426f92b20c6413744678112023c04a804302a6055c117938502220aec1c88fa688cb2594231c319127d0e6e18c892082d705acaea42138426226c1cd44298f9a1fda1cdc21300d60e6c23189132b4a1a8c214914d08c318c41178f1a8737244c109831b12861184ad286a723c5084e1cd821308ca22341cd821308ca266c489846d08ce260a236c10d0a0a483a233c21307361194489890508c11196232846708da0c6c800851f05d2249a236d0010a3e23c2233c46708da21b4475446da00213d4039806f27ee1834481446780e601bc8e387f50fc2547418d82e910dd119647b831b05d224ba109c9ab04260c6c174824c87370e6c489806b08ca128c0ad832311ae08bc53d92191fbe012c72b43ed82b61524035806f00e601b403886f30d4e35ac6b88d25089a0fb430e80dd01be1a42232c4291225118e48984618646235a214c31b12850e862f495ee87371adc3e6932086e34a7c1d643078d5e126c24b849905762244849803483df0c6c5cc418d8346076a08dc69301010286318804318e20534358957481232c9457f405d8122017411b80a100122c8a050c05d2bee0246050809100aa08dc2dd81f2812302841918091046e00241b8811b063a2e1c11b88b90aa241cc4238805107e1fcc35d877b0c5e24f492e940b171a456c1d093dd29fa122c70b411b8122154402e96750235028619080a1063a0c8c5bf40a18122017400c80a1031a00cc183418d8142017400c8091031a0454089902a831b02448de80a1a6ae0c94985823701220c8c040805d003202840a39505239e522a050c4970946056c0c691b51cad024605082370122002419183711c661a4ca7840a1846e024400481ef064641cc1b8883f108e0c7471988b90a061fcc4b08805071218bc0509171170d07be048800900ba08dc5914091864201741918237174e2e5c839809116263f2c16291f881235234a30869328f50176191805d08c61b94423880508c208dc36e8321012251ec3498b970d76154c49e87cf0771024619088e7046e2c4c3728847100a0d1ca6494cb0466055c2c384570736024486e9460812315543178429086602440f7446388b60172230c05d0646118422d86e488c31b74191882507724f1431f88450e2654b4b6f846128ea2a6a230d3c50c7e0c8c36e88250772211438982410ced116e28481da88a32f1c27d8bd4887f35246a086731a9910ee23a8e24884f0ce48c243ad80f201ec05980b529690eae15d81f6870f4cbc7464357a13e099a175c43708cd0606015802903010aee01986310b720aea160c07903d90aee11681ec83e300d472b96e283df01ec87d41ed8c4642ac3134181a9e600d2093c1ed000d042e01e87d4814f029c085970b28a2238418f8180814f042c05a80b30162029c9e286030c1619ba085c3ab0836182c0938347067a0eac08585af1625042e2b59299024e0d3c1a683472c3a042c02581ef1cde4102085c127067a1834180862d069a4a6416083470daa16b401a81f10d660bac1e387011ca213cc7a6808909ea0f8c12581750342042c15d8ec31d0604ccb7d81da82171b9442388050b120d5c18d810a83df007c0f7823525ad0b0616086b90b5657ac91a42c187561e0a093c5ab0756049c00e81ef0096013c2638387278a15ac2ba860d0d720eb427a84db288e0b0416284dd084e020452586e5108e20142c481a102e9109e0ec84270f3221243728a4a875b18340ec86b90c0657bc1d69447058a292c16282c11f221b9441f88470f26201421381db010216240d08e8b05b63952213c31b05aa38cc0868006870f07bc35c860d060208749cf4127884e) (ReplayFast.packedGroup 6 0x245c2a790ea87e70fcc9ba406b80d645ba066c06b0199124e0358fd6892301ac829411d80d60472243c06b1c4111f6035934688f701ac893446f80d64dba232c06b21790fce0358708814b01ac05243a780d6201a1c2c06b20a90df6035870a86b70fcc6ed42a588aa1c040a84299854a0a6459b829d15110d269ec821081772cfc05d413f871a078c09f869b0d3a1714a0784b4852b5b8440a422ba50246a20eec6f501e1047ea0f8bda81e3118c07881dd104a047a0eec11f03ba2f7c4cb8323024e2d8a103c00903bb2f7c0d6c31b18950636a158b86823f047ca159424823f06340d6811e831b494ca6c411fa922228ca0e8bde81e3118c0c681dd023e009c07882952855047e231811f031a077414a80f1044e50ac2b08206815f02b40578e76844f0a54078941f052a03c41be8349044e0c7c6044227835a0c7c6388693120a31fa0d6d4c9044e08aca6582c5068e53dc0d64349852a5204078429581e2047c1ad8385074e0c6c623824d15560a540f1850906925b7c62443a7870a0d6c1be824d120e531c6148c1b0a06103c372438586b603c418d893125910d6e19b94f7024d07760c6846301e2047c1ad81dc86fb0c6c078435b933a049c73441dd88c6047cab841adab02055c4d4418d88c6063419180f0831b118c0c6949b01e1063623180f100120c6c1918b1881e3047c5f08a9501e22e6c14e818d175a06b404085fd134e268431f8457175a2f842a785610602076c0ee8bbd10ee2f6cad6948a83bb2f2c0ed850111f2146c7b7859b0aca245c97941ad97361174a99948b0a0624145de418d81e22f840d6818d0dca163c2818bcb22b62ef20c6cb9b152a063442487a9108a1c4c5cd829d06b60c64a458325170e296c33b41ad97c22a540788b9b053a23e41c285fd0dc221243d481dd034206b40d9835b0632522c1928eab170d0776078838508ea19c421d851b261a4ddc01140f197c203c40ed81dd0cfa1b8441f880b298e17ccb6f86bc83bb020428486e5108e20140ee837d0b0e162422b81a126190df6582805d298e2f6a0eec6bb0aa23ebc582805d221a2f6a078cbe1175a076c0ee80810a1203c20eecbe106fa076c02a81d911f215842a5851b179611bc98d850117ba0d245ed9209074e1dbc44981dc86fb0df40ed440f908e2014207437d977a2eb45f08a950a0e2f843728847100a23e49e287cf0c7e028c2fe8eeb25922c1208fc11f06fa11e45cd437d86a6522c9009438823f0c7c23c8465143e047c303852120020df418d8c0907261584449411f823e326c23cd0010a3211c208fc6b7023e183428c900118fe3274064963918e1047e08f8471867a0bfc303846c823f0c6c08f8c0888db1b2c94a93291591119628f900108ca522c35b88b488cb147c80086b7063e0c8c45a8b2a88c72f8c652831b0012313a214d2350d763a6a11fce43106e08fc78c43f385a2350a1f6c18f1f410d2e30885d307c90c766418c8b14823212158cbbd04ab510418f800918fd092622394ce8273352c09d8d3a824f0cdc445822f2cca022418981990ccd021e117916080e7076c1db821f001228a2038c5550c5e531c95e88612e42297a037c09725521ffc8fa406b824e0c84038806b107e1b8436186e520e601bc46d88c30ac2232c284886680df01c4035883f0dc21b0c037920100e624ac18d88f480e701bc038806b107e1b942b083ed0102140c039406f80e201ac41f806f024d01ce48288f080df41cc236406b863a2414035406d8c5e0fcc843862080d7118c03681390fe6049c037824900d6021c1f6825480df01cc03787f3238e25bc475831b0086248212ac34b024d04e609382b1024e0c8445e88b100e601bc3f9846480db01b418e807300de1fcc23191c7080204e403881051326010c12a41398802049c18f87f3024e01ac4818429063204e446f42b186422302036c7cb00da1fcc0938319124e0ac4093832100862302231c127063e23c21f6c31f024d0c760938321063e22c2158c12704930c7c214421383c60d92093c071024e1b8403882130d7e1b0415882492dbe2462124c31b042601c436082b10d7e0024b6f8948824f084c41f812708e211ec12483ed0f360c7423143ed87da0024a248071104a18ac3e593210d4601b423c831b12923164490447980e2246462c88ea80db01cc036898e87db09543e683ec849320fc124800908f1092635d883f0fe601bc0398009049214ac49744798fe601bc039842908fa0c6c23c447d8fe6249c18d842888f701c436e8009127e0c6c1dc447189ca11c441f4249907e0c6c12487f300de01cc295932111ed11c623d847d063611c223ec8b70646237a23dc63b0fe601bc0398f8122c610a418d892708f3471c497442980de01cc21444658636471c45b8fcb118d10a647891c711ed049e1098127063b0c8c004831d11bd049e1098463001220fc2148631024e3e0418d80710fe61f2c037807300da249c8e3892f0a9211e412691d10a0611944904479863601cc03787f3238e24bc03895a50ab61a8c4a48c590f022482093c83f085201c43f9806f00e6241447891c711ee11e4ad2855b0d46246462c88eb10ee049a23cc07300de1fcc47891c711ee15243e5807100da02048e8850311d611964b0809507ee0e248d1412780e21b740934463801222dc18d88b0885310a4231800911be))) (q (ReplayFast.packedGroup 6 0x1ae400886bb1692141c35f83f108020aac19586710d421a9c197926706ba0bf4096833700be085434786851b4e35dc6d98daf04fa01ae0c2806a866f1ae44538a99115e1c542b48ae6865f1ae435086a705ea0be40008ddb064a138c10a8f8d1baa1764577432ba4f21a8c3769726861308a4b11901c85cb00c4a0a80b680df141403742cb8112023c49982c5068a48648a6815705c901c6117807084e7123c97c908484df11842d8914c8197032c121829e844f029c36e920124a6008a0fcc07900f645da0e9c2cb236d02be03a8089011e09bc0ab815303f1025e021830880db02bc036809724a621cc30580a70619025e0369253065d01b605386dd012e480401194c90462227c90094cb058a0d1c05386dd0daa1ae42d581d300da0414139927102e20dd2036c62d0b561ae4a6482332996055c162958128a21b542aa839d1fc201b4061808b2a1256d204bc337298e029c9f083370dba029c1e583b9162602bc04085030c5e073c41f80a7012a025c70982270ad60caa1e5c337015e029c31783cb03b20c6c1268503039e2114389926516264b7c9e68e148797073c41f880b097e499458985c1012a4d4a19bc0a703520cdc05380af097e140c0e78847100a029c3e792de866f029c9f0430d84b249949f0869303530c3418f8c02815f06a4057854f255902be90085670ab602bc5b741a98352156c0e7883f0fe60cbc2b083472996051c19b83cb082e14a47f9848f19a5105e1978561068e532c2ad81cf107e1fcc0a38337079606a4a6c43cb8daa1c0c31f8147039e2114389883f0fe6156c05383210cee31f4294952e866f1bd407894ab0a510cbe0538b12835320c40d482c3a8a222e20d4ccdf0ace15942a7855b1216030c0d4925324f6037426a427584ea1b44330870306be06c436886610e060cdc97f83cb20e108fe721823f0f72392213ac47904ea2094308427583624f140d59478814f0b0c19780a7242a4b2205dcc1706362ea2053d3c5067a484c19782c3242a19a4053857513bd029e161832f2dbe029c082833d0daa182c05d86dd251a42eca5383690496452c7d2834b120e148a053c33d0daa0cbc16186b9017609d40538603251a42ec96d80b106d2212c857824b168a2d04a1f40a7814e0cba161c32f298e002426e856101761b5419786b9020a0b0c20b8fdb09b10b0e19792130012041405d82c3034d137605d832f020a002467084d9a02a4b5a26ac17925b205f2264cd03012e0122218cc1f06362ec21a0d3c100a908ae88c843083f708ac7c740bb8a9215c42b784c9017618c494481fb0cce0d0438140bb8176540c1f844c98176540c264863107e113260d89503017613241b487010a9215ac2ad93210d4618842c891bb07e1132615683f0817715242b8856f0ad6156c05d83f70c5e448433482a52042030ca6d808b15a5131e95190d2835f0c6c0d744bfa85a02021d9c6d5076512f6958810d002912d6a6386e5108e20145fb87cf176512be2568c93063e2f42256cbd10636002461e44a3863e11d623a8c87094631b42508c89039e21143899543063a321425680490e0e18fc5cb831b2cd23012256d543063a32144a784ad19164354900855b0aca2a12256c4a11912073c41e8f8b26224f84aa1831d1c0e3212251c4a3298e320a251cb97094232240e7883f1016550c18d8c05012a128c1c485c703b21cc2251c475190e128464481cf108a1c4caa1831d190a452422b8e070ce9128618e860719090c76a30831d0942320a24ec2c5064a478a18ec31d19162e5c1918b272402580a18ec475190e16ec2eb86f5063a2aea23acabb0946320c24e847489475184250c02727c111d6a308475190a167c5cb85c110123e2c18d8c0524a624cc645832521a512760f18b9688eb2e5cb02865928bd116e1a78b4522550ece1a792b886eb40548e084a6861b54345c042738cc218b42d482c529ea48720e7c30d0dc21b0c0e782730d822f44b6f832a861b09cc0e786e10d860c8c18696df063e0c6c1ba430d864609cc0e786e10d821b0c5ab920106190dd65949201180d0cae5cc9505063248045c242738dca41cc0e78a4320e6073c3728cfb039e41cc37086c317ae0c8c65c8b5a839f1b843609073065624140e7856124e60cac0e78fd10ac2241424a9073146604ac35d85b31645073e195890520e609cc1ba83b3094216a4a5f81ce876709cc19589050dca41cc28483b313d2017453343b38c060dd613986e50dc21b0483984a284e709cc1958905014e456c1f84273814e0cac48282730dba008a195c6e50656193c2b0907306561b941ba850728410dd68398bc920e65064195c32b0dc21b0437290730dba29c42fc8bbf0aea0c8ca8d831b18560b141d9432b8dca1b8436090730ac233ac30186e5065613d41f884751a150cae2b086e10d821b948398ceb22ba1b9427a81b50ac6380c2a793ad284e2a2a139c27306561b8437290730c5618148c986c119d509ce19582730dc90cae37286e10d82127425684af067a484c66f865b0aea0cac284845b0dc21b0437286dd130a24141ba432b934a0caa257c6e50dc21b048398605094512b624e86e10d821b0c83988250c0a33fa251cd150a1229aa250cd1300ba2db224ec49d21da1b9437086c10c0a0c7c92b449da1da286c37242738daa159427a86550c5645cc3438b6f04e6) (q (ReplayFast.packedGroup 6 0x36c40cac1bd260504b61688d408253004c06880c71a55046635c86b70c210276094809c821f1bbc148819f28260a9204ec3d9013a004c35c86a30d421a9c35b86a507c64a049e08611021e04648798301025a10541b485ff167a0ce419d82a524224efa096c6a10d4e0d7c10788f2821f1ae435d82f10d6e1ae404e86110bae04b46a28d3b007e004c6a082e3021e34fa096c6b70d72027430893c103e64a041f180130dde1a8c35086ed060204b416f82e306d217fc071818f07da19ac09782630b2a3e8c4688163220904b66b1814103b600241db409d813a374c094c05300261ae435d86ed03e63d948d883b508460d5a04ec0130d721a8c35086b71b8200fc30883d907c6175c6ea8ddb013a00042ff8217247a45fc38c843d206e375c826861d1b6d02760098dc101a21bbc37687a3013a3774209844102824032087c21704da5dfc91e40e1807e00f46ca401394b2004a04ec04f21e9017e8068dde8027004c04e80e100be0acc0dc86b706021aec2c98ddb1a02087c37786ed027605046ab93510825027602f86b70d760d8c0964013841a017c14986a10d4e1adc0ca830106a60d740098d751b260614035832b263e07f401d82fd042634f2035cd7502520272009c6b7041a0654180805f0d7609ec009806b021e077c228406b8d6e08340ca83010d72004c1d881e100be09ec142806a83c31adc35c97210c221a9c90993c503f617a41d9406b8d721adc1d897210602043c0358611054e0ab410682930dde1a8c35386bb0dda077c5e38bb7292e20a48678677163e07fc040863f206618842ac817905ca1a020efc6b703c62a1a087c6b90d6e2fcc18d800918bd004e02f820d0d6e0654180827b06ba1ae435d806d00aa004c0f08285021e077c0ac41e18d6e1aec27a843b0be1077e35f86b90d762a648fe8ad4821f1ae435d806d02b21afc08789c706461c5418d8a7d09562bea087c1cf107a1f9c41f87f30fbe017c37786a10d4e1aec3768a93152229cc246805d188a043c26b8d0902320aac54a40138d6e08340ca81cf107a1f9c41f87f30fbe0c0402a86bb00da017c13d835d06a61bbc35c86a10d4e1bb40ef8cd7050a056435f82b503c2004c4bb848d1c120204622810f09ae342408c82ab16090ad635f81cf107a1f9c41f87f30fbe0d4c02f86ef0d721a8435386bb0dda2f3c5e0848d1c120204622810f09ae342408c8bdb05570bf4140855883bf073c41f87df0d761ae40f181df19a20a144e3810d1fde0c6c5af84ab05690a1682591e91b0e084c09b8d6284f71ae435b86bb00e6076c1e2801100aa078c0ef904b012a3344822419580be1ae435b86bb1afa0654067807303b60f140368d912d6e078c38f8cd114ce1d84678936a841b1bbc35d89d12b6906560ca820c84271bbc35d9621067d06566be86ef0d761bb4155813d032a0cfc209420d9afa1bbc37682ab027a015c209412d836a273c25841299aea1bbc35d8337032a04a4a9c409d866e04f402b8d3c80bf0bb4270827b0d4e0834350832f05ea0d8c176812b025a0d4c02f85d7099a1bbc35186b70d761bb41989443050a1cdc1ad821305a202746ba8d3d028654dcaef807304f30ebc02a409d807a02746bb8da70286061498f409d837a0854102809d019e413c6c142139b0e36c46f28d9d019e09e4109435b8d724a047c781f286630f3402f432f84f60cc41b0835d05da04ac1978d7d099a1bbc35b86bb1bb60d6c0a1953700e64f0c3b3432f89c20bb6106827b00be1a8435382f906ba5baa106c27b00be175c26686a70d4a17a42f7820d05da33d419782ab06ba0dd46c18d891a9e35fc13e818b07c20f8c6c08d8501a612421bac0cf026e35746b28d59088209f40c2976507090cde35c86bb027a04dc69d82f11aa10aae1558d5685db0bbc13d82e306ce038402f812d050218143b582b8841b017c106828103fa09ec14986b90d6e0bb4096812b00e6076c1e2832b03c60764008888313520152176c1fd05261adc176832b80e60f1483f81ce85db1a9c13d832f06560bb2197c36306c2403a176c05f0bde17a413d85d7099a35f46c18d891a9e0d746bf818b05d90cae02f85ef0bd209ec26680cf0656355c6ae8d6506ba11046ac818504fa1cd2195c0cf007a13340c18125a76a049215ac6b9163a2abc0ef8b8a856740bc730427b8d421a9c35b827b05060a04ae3427b85665c847f386b903e61adc18094171afa09ec00842b3a6e6017c35c86b700464ff446682370bae133435b86bb079a0c04b958d7d1bb2375421c912d2d420f046e98d570f6e04ac39395df270e5c6a02fc6b90d6e017c30842ab826e35f2109c1bd042a460c887406b8d6e084c1dc405f80be1adcb9086b903e6505c180801100d603846be827b826e050c6ab84e11bb501ae35186ed2c460ad202fc6a30566017c4bd886280bf1adc35c972103e60aac19586a10d4e017c03983b11b22499c1ae8d7505fa050c2708d9c80bf5c8419586b903e60aac338829307e2100402f8d8b147a364434280d324ce0d746cf8d751b2609ec035405fae421ae435d815900be0cbc4e3946e865f0cac19b8001252e0cba19bd7210d720044283832b0d421a9c1ae82fd025a0cbc2708db0865f5c8435c83f1226e085401e827b26b61dcc81b87bf0e32133437786ed0d1e4f7c45792632ec60f246f8405fae42) (ReplayFast.packedGroup 6 0x362069c0cf0dda004c35c805f019607cc1318f650232008435d8dcb1b6a368c52780d31b8a036604a972e81a7175c009803f01a6371c3e186490f79034e2eb801307b6373406980630e3240dc97140d380261ae435d814105e23502067c02100261ae435b80cf03e6071c1288237236200dc029804f01a6372c6958dc51a82293c8cb840927e249fc6e3814107b63732069c0d3019e071c8d8804f00a600dc35c81f3046e094408c805f0042004c35b91b9042e36bc6948da91a7e465c204872f27e249fc3ed8dab0282437c2f383db1c01034e06782510042071c8d88053009e00dc35c81f3046e046402f836501a6036411e8d3481b3175c33980d91b5237bc56f85e71bcd03662eb823b0e321c6c3da87270f86465c69c85e71a61034e0098dcb1a56371406c823a819f004c0338d8f00be368c0108a4f0232175c10240678232017c0658365019e175c01080130dda293c0698daf0ce636cc03385e704ce36ac88787190f6a42fc3e18dad2e0636a2069c11900be032c1b280cf007a175c4b59706819f175c02f80211b16366c56f86731b2e179c6cf40cb8196086410b8d8a8197004c6c782151b45019e08c85d700ce017c010801306ca032c6c78da3149e0812065c5d70ce602746c58d9f15be179c6cb409d8d721adc35d83b100da020e89b815880cf017c01080131b5e372c6cd8a4f042e2264b83405f8d721adc30885ef00be020c01080670bd21adc35c802306a607cc2eb83e1013a032c3398d9f1c02086401e83b1019e37d427c9238819f1aec4e38a9081971a843528365043236446ce80cb05c613ca065c6b70d7633b204ecdff1be2366c1388219007a084c38c87210f6a1e44b4d80cb1bee5c0c69a40678d6e1ae42f7805f00460d4c0f980830bae00842f48067019e37c2033c0e10026008452785d700ce37d46f78d9f0f86438410940678d6e09c433983b906ca08646cb8d950f861ef43c883230545017e04180210d72017c6f885e91bea19cc1b282191baa365c033840505ba0b8c6f38d311bc23574204818b08f5017e2f482370106175c01086b9013a033c02f8def007e1f0c3db87bf0e4e1c8c8cb82131a7210146cf405f8026008452780830bae1ae433983650432017c6c88dd3080a0e0c696405f846e19cc35c82dd05c6017c6a88d5b080a0e0c691405f84e210e435c80d31b26017c6ef8405269234ba069c67304e210e4ba78486819f004c5278dff1bd609c42488dd905ba0b8c6f1818b1ac1027600986ed00ce099cb81809d1b3637dc01e93270425027604e8d9f1bf600f410990e1217d0276138867306ca08646cc8d910e1e0b741718d9303163542041c5d70042004c6e585ef0bd2034c6e38dcf010634ac6e082dd05c6370c6aa827d03161244387809d1b89020e0098dcb01a6033c6c7803d0dde1ae435b86ed00fa099c01183b100aa100421983e11b9a091c041927f0e5214040e440cf80261ae435b806721ea10140f98dc5006e34ac11b8410813b5c0c6e4406780a643d2010c3e30d461bb40fd809d0d721adc0108d9d07b206e4308402182520274009820d07b20f7c0708021019e0644087871900ce363c91e8d8a80cf004c1098da3042a019a087c0130f6a40dc0ca810f04325c1c13b8da0832b004c6c78d8b1b1a085c82640cf8026087c38c87b5206e033c6c78d971b16083c0688217119e0a446cf40cf8026033c087cdc71b4637141b782150329033e10c970703c236a41b7969b27620ef46d684cd088201ec0878db280430274094820d07b20f7c070802100f20b740c8821f0e321ed46be80cf028637546e9900d27621104266810f1bb9087e00985ed1af6084c6ba419181c62662010c28d07be004c376826100421c640ef85ed00261bbc35c86b70dda084c6bd819112220ec413c80228427086446e402180261bb4130828d07be1ed410780211b7236ec9d8836f2d3613341de8dbd033e110403d88ab054a36fa107cd971b2a0dbcb4d93b1077a3664266844100f623cc0878d9e80431ed400980211b8e37149d884d105de3552010c6b90d6e0864068826b047201943908791053e0d4c010420d8bae04620fdc443089218820f0c0131b8e5c1c6d5412987c604642eb809d00260f640948d8f1b2e36741ef80e11b2a0dbc0ef87190f6a40dcb4d83bd1b3211046cf85e91b16085c826861d1b19077e0098d8f01a248f40318d8b027636441718d5082530f6408c85d700261ae435b803d0252371c6f0821901a2019438c8721206e1e44b838dab04ee36ec03c828711e60da46c190a9004104a61ef803d02320f640dc85d7002604a46ef8dc50432034403287190f6a40dcb838da90bd237bc220919908fa157c2ca8d80825300f42eb801306de077c6e181e1042a37046d185e91b9e11041de87bf0e4617b46bd81fb025205b46a08595146d07ee13e80130922062c1718d5483c300f42eb801300ce1c643da9037077a06542208da30bd2373a033c01300ca17b403381291af605040b68d4083bf0dbc01e85d708ae1a8435b86bb043203441b280650e321ed481b969b077a0efc22084d1099e157c2418fd3032a077c2f4870315b62be20efc0130d461a842ff8da71b5a354c03d8595033a19ac1b48d7706b22b1a0dcc5d7002637346f983df007a08640688ded00ca0dbc38c87b5206e0ef42208e010bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc1f8809d00d601ca06ac04d01a61a9406c91bf01a9036601080130dda019c35086a72572347206ac00300ce034c35c86b70d76157406a80d90b2606dc1f280e1a1fe541a06cc0670042004c37786a10d4e0da41c082f481ab034c2ae802100261bb406a869081a701ec01080130dda1a4435080670d4e033cac193bf033a23bc17e40cf8042004c93d404d8042004c3768199009a14f4069804d00ee008406784850902092466f92ee819f013406797030006008400983e50a2a49ec97740cf809a14f4226802100261bbc35c86ed01b2033c13383571eca4f041ff8fcf2ad50366026853d0332008400986ed01a7164410481d4819f013403b80210d46033c97784811d6a1a7a067c04d0a7a1a8400186a5019e13cc0af819900ee0084009957f0841033e026853d07ce1adc35d84f50a2a4bbc37a806d01e2033c5a782231ff1033e35d8515009a0f9c0a3853d00424bbc37a80f10a561fd440686b700da01cc302881509ea1ae4ab28ff9021a51cc5f9404d8332019c001802100261bb406c804d01a6032c070810f0d22293c1f2863f1006019439187db019e08dc08c810b01ce0474266879f013a365a08ec5930d6e1aec291411981b2034c010804d01c2000c08783e50dda004c348863f00ce032c52780650e461f6c0678455051606644888119099a08dc1e2809d00d5046601086b900ce032c11b86050d6e04642578ae3152651dc570411980ce032c27083c5013a0cdc6ba410f80421a8c37686830c41034e01080d9009a0664033867100261ae4350825103e614ec11b8037009e043c223848509021a0c1f18e1f0e06589426680d3264a36c41688d3e821f1ae40f9825100ce000c01080130d461a9c35b86ed0d220f9422a880301ce49ec0a4926b03620d440b8404d81b20f7c37786b90d761bb4087802100261bb41ef86910c7e019c06580030ce201346e38dab1b2e09b401e90f7046e0272026c01300420f7c93d819901b21bb43488803149e0464045804c8233019c065810b023a0dcc08c411d807200f46934119887a01943cf8719099a1eacac1852507dd042e03380cb004219c40098dc91b5a3664699826d007a090c87b404d802600841ef927b03320364376869110060f8403380cb0dde1ae435d804d02c60ed42cd836d249e49442668525023237dc0858d98823310f486d8e5a821f3d94128842f2e5d036635186ed0c4d034e009812d1b99020e00182df1ba9019e01086a30dda019c302971e80cf019c341802080cf000c010867100261ae435d86ed0d2218143d1863f2bde49e4130801d006606ec04e8d9b1b1e365c92f8d8d1b2210e413582e305ba35446c9818b21d21194828871d08020ed40708d952e2e40d41b7811c80070f6400140618e020a441444003804219c41ed83d5000637b46fe803f00c23674033824f010637e2030c0131b9a008430286710d721bb40f991cb046e4c946d8400381b2004c01083d507b61bb434886b90006018401b80e10a7604cc0f940618006036426682d1002600841ea83db0c0a293c376869101a61ae403087190e86043c0f991cb046e04640948133009e14ea099c07b078e025404488210ada1942094c0210ce2004c09c8d411a92221469f410f8006043c041c02100261bb4348863f0d721adc32a861d04c2020c1d8410f8006036426682d100420f5406986ef1a7a354409d8e471ace4b940b3956880c3004c35c86bb00c604ec09c8d5505e2084c0ef400381b213341ea83db01a6043c1688013149e1ae435d80610fae1c74001806300ca04e417880ca8007008400180e0821f008430286ed0d463b9a030c0130042293c33886b900c207cc11b80030232043c01086710026372cb428dc88233008433880130231000e16880130d7200dc001803f0a7637146f58da91bd2356c6a2816d086e09b409d846f1b01033e01086710026033c08ccdc5264a36a2067c013149e008433880cf021f4c946d696851b5d018607080cb00c2033c08c8d99062e36b2030c01301c2032c01086711b8a36a46ad826d264a04ec190806081b3004c01083d507b6181452786ed0d22034c35c86b70d7626dcae4844b1eca038406580650e461f6c06c8acf0026293c07080cb00ca1c8c3ed80d9004219c42c1810f02320bac6f541198026293c06580650e461f6c0108671019e5a146d78d9b04824c92087cd5f02760f1206cc0210ce237b46fe96851bf1034e01080130dda067427783d90d220bec4db406181a20182067c0210ce2004c6e5824f1b91019e00988ec80bf043408484928043017c01080130232175c06780d300ce36d46d18a4f209a40dc38c80130d721aec88780651b1e00dc01d93c1022e3502033c0d3019e04642eb805f0042004c35c86ed00ce07cc9e08237245200740dd8a4f021e36bc13697050eda40dc3c78719053e0d4c06c410f8026293c37686b903e648a40dd801d046e4f041b285d70d76043c1a9812900ca00ec08b8d3f087e2b7c2f38d4682531c6439090370f225c1414f826b1b41043e35b86ed00261ae40f99229037600749e085d701b21c6481b97050602000206cc6bb00ca00ec08b971a81a7033c02f80210196034c37680130d7207cc91481bb04c63d949e086bb042e36bc6d080d905e234fc0a081331b6242846a940d984d608dc06c8da92e465bfa06cc6b90d76) (ReplayFast.packedGroup 6 0x334290900100e2028c55f80130a4240040388607193e03c43078ca10e925a4c59540cd814601c400980cd143e03ac17483b6819b03c40388013019a32343078cf30c0e2b7452084ac819b03c40388013019a183c6508abf1482033e3038c9e819b03c400982e90c1e4da430382b1019a1ccc12c40cd819a0c6c5ef864117b9033662586411891028e0388013193a2f6c18d82e9188d01c618f807117b60286306801280e3004c18f80710c1e2f7a038c31f152a23e40ee846300e2555c414882710163e2c18c8b8729120276318822f12660b2c74f826480e30c7c00981dd08c619043038bdc80b30b2c398404d80065692009c0f10006016404e804d002618acad1860b00e20174a9d40718026551202cc00300b24334026405f973624cca1540598006016404e81cf009a004c051935500be255464e8c0908ea326c03886930141017e02680a300b2017c4c4807100260632065c32529cd017e0518059013a073c41f805f01962e1c60d87811851032e02689890c6e02740e7883d1f161afc11782cb1266099419281d901f9028e18d801328450136009804d00b2047a02fc31f17b5016602c802700be004c9c0405f86320c7c5c340598026551419080132aa9013600985bb004601340ec809d0026016402f890500da028c23140b7a47e0fd2051c09d281607640e788450e2620fc00980a303c62e6c5ee81ff063208bc5c340a3952a2b2c3c08ad080bf0d940f18bde809b16ec04e81cf108a1c4c3bb883f1016004c0118631009a017c5cd8bdd152a2f7c36c85b1053a555c33d821b0c7e171c22b81fd0c4217fc1c491491f49017e00985bb004618c404e81cf107a3e2c41f880b28561704113822f126645ac231404da8ea0272009c09d014e118c009940b040e000c444804d0026167c04e80a708c61afc4ab80548027000c02f80130146002405b8555127a06b205bc09d009a00240e7883f0b7601541d581d921261bfc18d93608147000c009809d009a2f7c8768bbd01b621dcb1c8bac80bf000c009809d009a16ec1f88555127a5362009c0130012033a009c0cb00be000c04e804d0b7600241f8862f2b460174a7c801280bf002402f88f9063624c202fc00900be000c36c86312b4a16c44828003013a013405181cf108a1c4c2dd8353177a1a4c2818e091c2a2eb45e583890aaa0254a1b8e112bd6122c0fa80b680bf000c04e804d039e20fc40580a708c61afc0f190050f0a0c6c92486990b46168431895a5049a017c12a8781286e306a02fc0470712041cb648015060e100402f40cb97ba0c6c0048c48809b034c0268009170d013619180cb013a052c066901501a6029c23186bf1632182c5b186e1108a1c4c02694d501c101367058b5d0c5a485422b845d16760e8c8c7900900c20132070c60316c1034e06980ca81b3405406ac5ab0c5a07b4305924d057e20ba069c31b2bea0336066809d298e029c23180271c1641cc422871301a60c6c60d824d0e0e19043018c4881a7211438994c708c602045d6845d29aa180c5ee40cf952a0c6c55540cd8c162f7c01381ac8197032c0048c4681970c6c5ed409d97c20c6c62680091945020e27b8a9c80d716ac316914b03da0ddc1fc801f034e106a033c2c5068a0c3c188823102a6030a030c46924a901361998a6c806b18fc32082948043000c7ca4013960a01745ed400380261bb4010800300d600d402684810a2a1a441f282911f8a1a7a026c03500d6000c01080130d421bb4352804d0d220f8c27982df00263704350806b00061a9401080130dda1a441f184f3006a019c0418ddd02460002026c035033e013401080670ce2004c377845500c21c0434191070c3a1d14afc8353013a370400088531b6d02761a9806b000600d4266804d00260d7c16f80e72e0602746e58dc71b8a35b46bd80cb1aa9027603584cd009a019c001809d1b5636a46d78d771aa635a4065c137029d02760108671042e0c5c42983c5066e35e201ac03500d600848cf8683019d00d601a809d0d4e01ac03386b702e10276010848121e201aa01ac02100d6013400186a30d42019c00986ef0d721a9c35b86ed05fa571c0ce84e102560274a36847727be0e941ca8691006a115488397030c3a14ec0eb409d80260da403584e1033a008402680030dde1ae435186bb12f6410c883857d07fa0274065972f07ca121447982290775032e00986ed04ce09841148910813b019c35c86b70d7607cc1f883b1019601cc56c8d9c80d70084350809d0d0e1a9c04e802100d6120403386a12572589204ec02100d6121422386a3033e24e41dd406b809a008400986ef0dda1a94348806b0a820274380819f277d027604e806b0026008435b836900ce19c4b9683011bb237046e880011afa10dc10b80cc813b1bbc352804d00d6150401080130dda1a4422a806700061ae435b86bb03263ecc88485930cbe1c041f289111f8a10bc85680e080d7008400986ed0d221154026806700061adc35d807b01a601ac32f87010ae2156c06180c5013a244422285231bfa36c46e68df31bca34dc6b9821704da10e40c48f42813b004c010806b0dda1a4403d845501a615c432f80c30ab6000c35b86bb01ce5c0c95a406b81a601ec01080130dda1a4402686ef0c3a1d1406a819f054a23bc1a883f716f246ec00980210dda1a4431f86b90d6e)) (q (ReplayFast.packedGroup 6 0x1c4013807f014a182c1b2940b0c062a6a052c07f0c160d94301940b150502762a4815b017501fe022807f15ea029cb98407f80fe004c065807110a20c949a1407f81963ffc4238805107a3e2c41f87f30fbe01c4022807f159a0c0c04e8fcd2622162442887cf08b2117c0c2827d06ca02943ab933721da2b52065c09d008a4cd203fc09d008a032c1028af51ffe20fc42387df0fe620143178109002609cc03f41099f9601c2065c09d008a140c03f4071808a032c2f294c7013a042406580710a064a9a038c10900da0274065811b06ca1b9441e8f8b063601c455b411b813a032c3728847100a0c6c3e78aa48213032c04e8583298e04044e486e5108e201418d8aa50c160422065c0cb1686046c30583652b5e029c5509073108a1c4c04e8a8f08ba5354301971c8237011454c40cb808a2a64036809d0b064ccc5508fff108e2014a638a8f019604263e78364819701b4550809d0b064ccc7ff883d1f1601c6ad7807114e902ee3e09132813b011404e8a991c16020204ec04506460c6c05d809d14ea013412640bb95d60134540409d8646009c7058a7e80ff2d0c56a407d892e1264357863105820c1a02ec63104c20894132404580ba18c47c0806d00ba073c41f880b013a011403e8631075a01fc44e887703b2016400a407f80fe011405d80cb041a06a2065c05d0c62073c41f87f3058a24cc1179219064a051c7c6863f0c4a0f9c8e38043002502ee04e806d00ba18c403f807d008a073c41f87f3041a30941629219028e010c0d99527002501fe02e804d008a083403e800900da01fc61280bb03b21afc60e84bd170102ee106805480ff002402e86310d260464126407d808a0174181807d0d26013412c407d80ba18c403e8353013a01b41d68303008a073c10685bb0dba01fc18d83b9009a502c12c8bb31c1216c45d5814d002601547b28549023e15a404787c125760c245b2407f80da083418d8bb880fb011403e8877275501f61069512808b0114106809d197e02ec0368cc3281632f402e8933019659a2022c09d008a0b1402e93d500da073c41f87f3101618c4004921900b2010c0a381b303b2004c1f388330b81011608d809d039e20f47c588450e2620fc3e5806d00ba08dc99f804d0092117438390cf0c7e09c403e8bc917061afcb448631235e0f9c8e8840b081a011403f8725074e0ca49ab407d839e2114389809d267e01749f0804d00921c1c8678271052618fc22e8353023620fc3e5880b046e18c48d783e723a2102c206807d008a01fc1c582670f1a1ca40ec87850dfe168c1be81091069046e08d9207185d046e04e806d267e502caee409d80ba0644103820d039e20fc405883d1f1601742dd830d0236262404e411b80da083c18f8475023631ea107c06d16cd046e0e7883f0f02046a103c20d00aa0174026820f0092073c109805d107a3e2c0048207279201c2109c06d00125772107c1d9041a073c41f9657071a202c00486052046083a103c2af0c6e073c41e8f8b009a081c040420f98420c6c5d9420d826601720c6ce190319082e9409068841308b43ac4207977e2c52102cb4300d9017602e85bb01a60fc20fdc1950025024618d809880bb01742a785bb0dba07ea02ec20500da5214a308b1300ba52340e782c50d2655d40098fcb012108162dd86dd21da008a0ffd39528d2002465741fb8312008a0fad331002506ce0ab822f08e60524312805b0b625a32057c637032902a60578730806352cc5a9401b8a4208141ea82050ac2159c36582091fd606cc28e812f004a006c01885c90bbe02a41da41b383f608247f58fad040a15842b381f5009a1b2c2a7820b213a06cc0ff82fd1e161e74164820d085a05b4aef820711f508362b0900103c2013419089dc83ff3facaa485e903fd082e62282048413400402683471625081e03c887d12e22312102c561040a01348008607043a0faa102c04d07ca08143348d06840b159c16188aa83ff4ca410592d283f701348008a7683eb013430681f283df395415041e183ea183c9bd81ff03ea18c4b498c8f03de301c117804305762e640fd8c91192a4dec0ff8c6f157a48a40f082931052433a0ffcb99064604cc59441f583ea325a0f0c80b03c2515425741f58dba07ec64881f508ea34040e7883f292e034c63741fb97320c6c6038b990646009c59441f59732154c19181ad165107b6282810d1fe907860f08607192d078618d8c070b760c8c5948659045e0b843189669192a32648f8863f1f1a269c19282932631000e001822a83bf000ca6841dd80064eea0ebc0032771075600192c28393000c25c41b9800607d20dbc003238506b6001885e834f000c260419580064c82012c003004906460019354831b000c82f4189800624f20b8c0031365058e001905882bf000c23f414f800651aa09cc0032d5d04ce00195a8825b000c7ce4129800654aa091c0032415047e0018eba823b000caeb41198006568a087c0032a81042e001900a81fb000c1bf40f180064462075c0031f75038600186b481b714a4a66858881a7000cb1c40cf80063fb2066c10d09664ac2051c0030de502862a3801280e30abc31b8b1480bf190433c401380e2004c05185192002033c00980710146146480080a1193a2afc078860f19421d2459586410d8a4c7492c832500bd028e009860d0026) (q (ReplayFast.packedGroup 6 0x2bc114817f017e4a7c1578427083105fe94f91c4815f062494f82af0c164074891804b02fe02bc1d5417f8096107c9e0846a81cf0abc24280890362039a00fc31b003d000e001942e82d3000c0ff4035800600d2039c00300e5059600188ac82bb000c40a415780060ec20a7c00302d105360018c128297000c67741298006292a08fc003196d046e0018a648213000ca19410580063312080c003291d03de001891481cb000c4de40db8006143206cc003188103560018bd4819b000c66040cb80062eda05dc00318f1029e0018ba4814b000c5c8409f80062f1a04ec00315d902660018b348123000c68b408f800632ea03fc0031a3d01c60018ccc80db000c635406b8006346202ac0031845013e0018c66808f000c619404580062512011c0031801007e0018ab48017000c54f4007892e004a001c0450c16002c0118007003e2f240018bc328162f12005c00b003f241400f400b808a002c18d83d7008e000c0e788450e26001c0058045298e0c6c60b8c2f009e4194618404f8c160112023c007003e008c00589052bb9001e02a8007008a073c00594c700aa0964281804f108e2014011804700d61f3c5dc406ba816013a02ac04d003d013e0228e0b008a1b74003860b0771001e0e7883f008a002ca63810503b2096428180cd000d011e022860b1c1612a40019257096a0202022c01f0c62008c005806b06e2011415780d3032a01541a082bb075648a4047804f0452442c0d881ab23890116023800b008a0242035c04500164992023c01f009a008c00181cf108a1c4c338800b008a011c902806b00da0c6c62d807f049901b6040906517dd01ae00580450861011e099801f803e182c035401f8016011481680d30016008c0a580d90016008c001814b105e16ac00f921507fa047c225862d0dba011c84d93091c16457c29180f707c9007e0a580230c5a002c00f819501a9011e011800b008e007c03585ab02ba1a2c5a180d4808f154c0c4804700d70114005902c808f008c00592150b56057480a91c121363f0c494863f1c16096402394d31645011e0e7800b1c1609645a188450e2601c402394fb0131011ea9687071671008e053800b16262414036400b80164804005806d0aa6062405380030dba008c31685ab0296040497688928017002c70580d3013a004c02384f50016052c36e8027242a182c2d5862d000601ac1198231202a47044cf88211c56336498b845306950276005814b004e0272023c1cf107e1f7c0238fef0016009c31680091f025182023c0a50006002c30581cf107e1f7c04f862d029616ac9768071008a032c84283e7008e452c7158aa719b2094498b84352602101c2018108814b041c05281a101b6002c013814b0176154c77f804881b70294005862d02ca028a052c0a501a6149404f800b0296009c035823323fe1e242a9836928c10296005814b004e074c05240cb820e149400580270c16052c00181cf107e1fcc8e381470012034c03580cb04a205d2065c02701a640544d692fb1395029681e8174813f002c0a58027242a182c95294ed0b5618b4b1180c301ca027c820809d000605fc66c400b801618c4317862b01b5002e00181cf107e1fcc0058009008a3fc2005d3d5058a0024021822f00b20b2c90c80132966513c898814702ae002c1548657216e1892005c00b2d1a430c9fe8391231e4fca03fcc5d20ca307a001c07f0006180c05280cb01b618ac7d840cb809a01fa052c07f0042180c0228003058a40b203fc003058a180c022902d0266000c1628603008a40b4302863100060b2416382c50d66073c36c86030b62011412c80a500fe01540dc81f700a6012cb6480cb0636307c62e840f1859032e4238805008a2f045fa8bb117e2140c0a6970924ee004a03fc003058a180c03f40a580060b1430180a48007180c00180cb0c0a036e36e83f10045032e3028603168601b40228003039e20f47c588450e2616c403880cb0efa18fc98880da81972d0c00180cb0b621b64070848b039e20fc3f986030dba004c31985270a520f9c0a3899128ba008a06dcb752a5a346a04ac0e1229a052404a9610800701340014095829208bc0a740038006180c0e785b10db2038424580cb0c620254036804519b604a42528847100a046c29f85372432036c32982590b0e115c8ed926481b7486412c80450c62211c402883d1f1616240d080db262218fc89e87c721f9046e4238805107a3e2c022811a8253211c402883d1f1620fc3f980450026149c1f3811b9fca46bc31f93111a26036e66387cf1a3502562d886d900fa0382001c0cb0c062d0c31885b10db2038424581cf108e201441f87f3008a336c2aa80950006046c00984c91f6e036a08dd15d0b6208240c640cb819604cc08d41238b6207e405680bd0452474a08dc0cb0b62412409186d901c2122c31785b1002601b40e78603008a3374aae40cb8236180c065411b823616c4091904902521b6407085b10c622244301806d0dba0114009848b039e20fc0c2805503b2337453895dd17ea033453341858b622244301830c823701342d881230db2038430185b10dba0fc40118fe5034a5842084ce41042e392a003c6dd035e001a048c09118b9032e02283f11fe10296053807f808a4992038c0a500fe01c4ab7407f80e2029c53b407180fe009c03840a580fe) (ReplayFast.packedGroup 6 0x1c600182451136493a037c00301a6016c0378ba900ee076c44d808100e22ee439986070c1e2ecc3208bb480df000c03784710006029405080a30c1a181c0488bfa814b000c03b80a111360204051845d200213d44ca87cf0ffe1f7caad860d0c0e2fba050c00311360204051845d00b6400427a80a11791028e02d80450146023c5e240a38146023c5f840a3800601dc24681db1136020480084f528a61f743ef87e70ffe023c5ff86c705fe135c2c4813112fd02864ca860717850246001889b0102117403b900109ea26547078bf4811f183c00140778006183c001805b00de2eec0698bab00ee0e343068bce80ef000c44d808100de034c5d58bd308ba4004039c00309ea0f841f18f7880e311e4001406f848a000a036c16b0101016e9b48002808353dc31880a9045e1cc4b329385062601040b8846680b35134963405599ce33f4656947117e1003e0019001056e39540f780111dba003c8d940478c0e000a022c60d000500d616283b6804701dc038401f9cae069a001c0030c620242001cf810005002e05e900280131b1c8e4929080070244001802302660022001c07300060244005831b00b2011a001c0910016007c02d8091009a002c18d8003049a01b401a810901b226e48ea87df0c7e19043ff815d0c62161c8d784570142028a01ac0910016016c026831b00da01141268003014a00d40b4813f0dfe015442a940102ba048c037863d011d00d6005804d006a016a052c0910016016c026831b00da055c01ad4c701465b1c01a40a3849a117402a405b80b6029a050d2a90329023e0aa815b014239bc0ca92cb02c901fe0cf81aa80e7034c004c009060604a4039808f099a02942c180a30012025c2228523063601fc31881fb241a0c1413a9213067a42cc9348f7e811f023c00480af00120c6c2ba80f7014615cc7c78275216502be18d80d4814b154c0048303035a04a2051c00906060532039c08f00e60134040408f811e0022039c31b0011013e0e988a88013013c0048129009f016c022814d259218c401380551f02011c0528097009e0934039951d0a0a1f7c34a409da6e2539429a4091801204a2016c553120a02746b7809129ae014428990010db61254016811316260b140d3402d805a060204ecd6f0122535c028851320021b6c48284950a2e0e5c62283d502c213cc16f8e1d162502464828091025102563a7814481232414004408f860604a2044c6d51d5a038203fc07f0101021e27384db07c901fe04383b880e301ec009406b8d8e431ca01920c80b7002c004c0090201002e900804d001501660868072808700bc05b400b8016009e09381ac80170e6c035809d01a6009c02d814700b201ac0ab800b012205a4482810500921dfc2e3885510121fc4a93804280d701ac0048059001606b408f831f0aa6117406e847480d7241402c814701a60b14066924b0ff2216c0a786d90b62025202cc0591265016e035805b045e0c4c088808e80d7034c02d802702a6052411785b10c62033c8a686270112257c7b2873080b7016c057808e80b7009c0b480d300e218c40ae859f00d6039403f80a300b620a440585bf1f02052a02dc22f017e18c433a90cf0c7e0a4c02d889682cb056c0b28fb881bb07b403940a380fe1174035400d86d6028c06e825b0019055e0b481e30046055a08dc007023613120dcc149062906de0c993708367111c9b841b18a4a16020d7c525094d06ae292857c834b149480940138a82004a0cac3f7002506461fd8012831b15c4009417f8a62004a0b2c5690025056e2b6801282ab155c009414982b6004a093c5490025046e2a2801280bf1b1402f4111a2ba09ba04fc497013d01863178060819f457408840cb80362bca05dc01b20f1029e05d8164813f12541bc409985920752011c0230772002c05d4023813205a401180a70026002c0268081019e032c22e96c702ba18c4052809f07ce46bc31f811b104e1c1a08dcf8b2ab20c1437e409f819602040098905013e046c8c391dd1035033e0538013004202045a1809f00df01bc03940a7814e033c06540a781ee1004053800b029a1524093863f2dce44f43188229235e0ff41fd8149018606ac0aa87c7208e06da0a4c04d0a924bbc8dd4127809a02042008023013205a4482809f02364f1c3e787ff0ffa1f7cb8a40a7819602640b4802302ba0134040845d199e241408d40998016531c065802301760ee402680810c060574482809f278e0134040845d1329021e22e80ca8087052426985b1064a4f440ae40358c060572005c0f7045e002c1dc805909a65994189844f0c32054c154809901124a12005c0f70c6208bc0138169001656840938a7b010e008c0ec928f02b9002e33886310016202c021818d07ce06cc82b400b814e002c9008022801720a4318822f006a555c00540438086004c3f9817e831b009c0b482e1015226bc0ae417f920a461c04f409992f6194204bc60f0176025c04c8353020102663078825014e05fc191809882ff025c0bf418999f200020c2d4a5094105fe30780ba81cf15ac00940bb829a02bc0944059a1da02ec31b938300b102ee1a38133045e0c9430580af011e3d840ae81690b3e076405786c501ce0c7c05d831d071a17144048f8b0df5039e2cf811b0b8a20247c590d2817f0b34897408f80460c7c04740af81ce)))) (q (q (ReplayFast.packedGroup 6 0x12c74880051e262074394871d00ca018c10b813b1cf60b8c72f40698006010430380a700d239ea053d019000501a600180951d0a03440208083046e000413f826d042e01a438c871b0e421de43938791053e029c74081c10632420a053c0030c1a3d9430386e904a2071c00281f7244a20742128e8f08025a048c040698006003400d806900ca02bc9ce819329d1025600680030082020c12b80050c1e4d3c13f939d018e025403180af0fee2dea04ac0030082181c93a8e7b0106092c74082370e321de41104041801a000c307808320d239d411b800104fe1b9c04a8e852186010405381c3011a233415e8005273a0314057922f00c5029e742800d0006183c303968d010618c467482151cf50106001800d012a183c0419069014e010403740a7801a000c3078e852186020c11b800104fe1b9c0e1808d119a00140579366812b000c04a8e75010608dc30380d1007a019438c871b0e421de43868791014e39ec93c921b1d01029e068826d2196498204ac2191ce90106001800d0c1e0d9403980350106181c18f8ac319aa0c9402095ae81070034001860d0c1e0adc74281f31cea29dc0068af103c6445c8f74073801a000c04180050a3e154c26583d51d26181c30783890c1a00b403981e1095e02541e28a49148e0a746678e85149a023446640958006147c2a984c509363a5c016813b012a02ba041c0030a3e154c26583d51d26131424d8e97005a12a401c80c70106399c03980a7027602568928e5e80e7000c28f8553098a126c74b802d00e5020e001851f0aa6132c063803907aa3a4c262849b1d2e00b4254814300c61c7c3d780db00e71344bb98e5e80d70034251403580d6025400181db00d600d4282808304063dfc06781a10b1a1ffc3f98519001a078418c80728107000c01a800101061ba4054407380e62e1205bc00d14d102a6001800d03b614142c186f50c1e02a40d18f0125f6573a054c003001a2e8c4ca86071741020e001800d006a01fc307860d01062a345d18b9f0c0e2e84320874905ce2bf40998b94810700340ed85050b06068c7808b7b06aa3dca03fc519000501ce1628311028e492c0a4406b80020b7c006803500d601cc03f832503b611d40d184c7017901fe00685830dea020c97d8f1700fe0522041c003001a076c282832501063a340d181e10a3202a47624073801a01ac01a858303b601cc03f81272b9501fe2c186f500fd01ce00692fb070d01ae0ed800d006a01ac1928583040602fc08386f5019a07845dd91fb1fea1ffc09380b70fbe516c03940cd800600040358035064a080c05f82df020e146430780471d8a03347fa80b71db258ec0c340cd801a425423a40bf80060034192850508ea183c5e28a912d1e02f60238bc280d700d40ed806b0a0a0256001800d030a24cc9f0406b801a000c0ed8107006a02547fa847503460c645c182c5261601ac0b08bbb0a323c0204ac1db020e00d405b80bd017e033c04a800d0b0e1ffc3ef929108ea0c649858b82812b033419381a323f63b2440090a30129033600680cd0005033e0068003153a3bf40d180cd8a32078205fc00d000600d42c192fb0a3200d42c186f52b9d02f600681db016e049c08380350b061bd47bf8ed9017a068497d858d10021d3c0a280ef030e1d543a392e1099a573a05ecf0103463c04a9c80e901e641f476240b7801a049c000803502ce0584ada80b71e823c0409b81a31d8a2a3417192f4816f000c3748000815f050c0a08e66815304c474b40358102000c01a86070a9e0034b6381ad166100d600180350c1e000c1909693161900d6001800d006a183c5d140358006003430396c717410006001800d000200d4794860d03b60f14052c1e3020500d602380a50069029e03187ef01b5029693e8002806b000c30680030d9e4f0400081db006a3052039c013089a054202bc003001a0b2401786cf04220be4acb95d88077003453b40018006003430780011dee050c09e922d1efa3a2428f851901e6066c91a953700ae3dd47948e531cc23db410c96d280030034001860f014a063c000802d0a2e146409592fb2c622dec7be860712223db40a08e531d12549491a821103123ca2000c003001a02940c7860f26a204bc74481411efa1484b188b7b1eda00041ed8f7a80033a240a08f7d0076000c074802f0c0e1834039821127820dbc00094c11e5209b40de83f2814b003400186cf0c1e3afc2cb813b1efa148428f85192c622deca92816102da3db476a8e5301de00e40528f7b0c0e1834039821106de00040e494c104da0fcc09c81bd1e51029675f813b07b63df2051c6eb00050286006942081230034a424077801a07cc0ac8299056e3c8a037d23b001b000c17f800c80b7123c013400d801a09d402d40098c82002202dc00305d2000c00681b5011e01bc02d831b002a09340488c69267e04344bf80768123000c00681b500de0c6c12681a1200213d402d80d3012230d460b80b90c82181c61740918006034c00681b500de0c6c1268015021a0914303860d012225fc6128c611c1e3192048cc19187604fc5544077848a30fa038c30b0c510036038808f00ee00340bc4077800611e40018245113614d4093407180060ba4001824508e2000c1b3836b05060914b1081970c0e023c1cf80710572000c367808f0c620cb40fd812d0349) (q (ReplayFast.packedGroup 6 0x28a024ce6507a500d62dd815d03c9003618f80a48013011409180a301b6023c0bc80b702ca00d4004800d2802190442a8efb0fbe05040248a3b04a626e2024d30f02d900260248a5700da0024687400d801a298a0bcc0a3095e2fbc686806914c251c406d8ce482e30a6c1b2414da62a01149e04011878a00440a6821a82db068c067416b810214145e040ed863e03b20b4c45d17710596005890880ab0be417982c5021d00e68728321019d00d6aa9803880370c7c01a400d801a0152001c01b00050236046800280630034018405d801a01720afc00d0415057600693e282b700340d441598c12000a0abc46d00050556006928282a70034b18415187d2000a0a7c00d19ed053600682a081ff03fc00140cb80060034065414b801a3c5a0a4c00d16f5051e00688cc828b00349a74143801a4dca0a0c00d25cd04f600693e082770034ae24139801a56ba098c00d28c104a60069264824f003496f4125801a2c4a091c00d2675047e0068b3082230034a7f40bb8176000a087c00d2b9904260068b92820b00349fe4019801a0062081c00d25f5040600695ca81ef552400140f5801a53aa079c00d290d03bea56800281d3148400140e58dce000a06ec6cf0005036e28f800281b3003463d40d5801a2b02068c00d03c1033e0068474819b00345ca40c7801a31d2062c00d18e502fe0068cac817b003465340b3801a2862056c00d144502a60068a26814f003451040a5801a28aa04dc00d174102560068ba2810f00345464083801a2e7a03ec00d174d01ce0068a2480d300346554067801a32ca032c00d1585018e374800280bf003457e4041801a2cba01ec00d13b100e60068cb0806f00346544035801a2a8a014c00d1819005e0068c10802b00346074005800600a400280010dd2183c3068607002e00d4b68927905b20b8c16e80391e423d8c7b8803700220c3c12f801502ce3b4a01cc00d21860a040af821101f200cca9283e5005a0f3a01bcf7302763ae201ac003001a0004303860d0c1e1b9c3748f4b1ebe430c15b8037027200d40a18eef02da0f0c7d540378d6603e41f28087021d00d6001800d0002076c1e2860d0dce04e40528f08802f00a40028035006e0854001800d0c1a183c01c820b00021ba40ed801705e2019c7908b7b008100e600682b703e63c8200bc0030002181c30686e70dd200b42a9806311f63d94682801703ad00de001800d006a08543078029006e00e418f803d10261e6419182d516661a740998c7705a6241423a403d80060034303860f204632ca01cc00d00061834307954e806f000c00686070c1a19ec41486ff063e49947f88cab240232c424e805e806b000c303860d0c1e00a41b28035006e4b1400686ff234900de54d8a992a96408a01ac03d037a00d43b1870d206e1c6c032809b040100d60de803d006a07a419181ea806b06f401a800d0aa606b453b40358006183c1b2803d005200d4035867b10521e04006831f01a62ae201ac00d03ce08dc53b402980520c5c00180350052001400086e90006085c1e280672a4a00dc0068001042e03447a08041027605b40b096311d5238e416f82db00725afc39683110e363c54393966f0469019e00185210c1a0bc47a0806302763aa407984ef2bbe0f9201ac029042e001401a83c50006147c016831700c73d04020813b26a23aa2020cf4102863b9201ac003001a18345a1800500024a047b293c103e650a403e842880530014014803500061834000802d1eca1b9c0318138806b000c01480d1000a010410c8f090c0e49e478a826b006a00cc1cb8068806b000c30380010dce147c7a0855300ce488c261810b006a0f5417183a101ea3aa479d8ecb02762c42033c003005a018e1f4809e808300a400280030c0e0004373851f0aa600b41e2804124f2018c26183e50d5e12644db844b0c51018e02883970976044c01a40419ebe050c09d8eef26a23ac201ac10b069100a600295250006001401a80510082034414980010052086478486e90dce181c1ea83a105ba49e416c8f411e763ccc78780f105c60d2475480e90276062c3b44029800a00d402080d100523c2401e80650e361c9c1e295df01e6440c7588e41026e05b47774029801a00140288001282a577c16e8029093e56ba01ac0030082018c03480d1000a0004374860f0c0e0d9401a8f5d1e1200fc032871b0e4e3d7c1e281431dde440c0b68e40806b000c00086e901a24ca41d0960f24f2084403780b3015a030413482e3006a019c7628f7f1e823d9c7c1818b037e08e43228c3680cf0f1409d8ec70c820c6c0338ab080d3000c068800104323c2479b86e90dce181cb07821105b200fc1f28f411e66030407e82e3079e3aa4266813b03160492031d525000901060028003006f18341784005800618343038083046e010404a8e8500c603440fb80370096001403482171cf649e480e4069a45e0192031c0030082071c74081c51cf606ec019801d00c63a5403480951d0a020c11b860d00e6085c0378035014e3a441da8401083a00149ce881d21125afa031c00300d202547428041010608dc306807307ce3d94031801d0376072c0e281c71cf63a0410b806f006a029c74891770769029e10b826d01a200fc03287190ef25d02031c0030c1a010404a8e8501a20f9c0418237000209fc0fb9225006e) (ReplayFast.packedGroup 6 0x3b2008c31b002d00260048011005a046c08181b6802300242a984c50d5e046c5a1802d008e000c0c991a10362115400892790c5100462a98009098a1aac5a18003005a046c0c981b108aa030405a91a109365dcc35986af07520e5c17e810f00e207c4a87400187260002007c2df0001002625d8051001e154c0b08013000206440728553004600b400280090086573a007c0010976014401680e5000a044c00480b1016a06c2004c55311f6069a003c1db15660c8c01e4005808e001c1e98007000a0184001801102a6040c0c98911066a004406580e3012e000c0a480070012018400d80810052009400785050279003e0018081012e1e940078126804b00440148097000605240048061026600940198f0a804b006c0018081012e141401c401b800e009400d4029800e04e2012c00700aa004404b80030292001c002800900c2009409e80070006141409040259d0e085c73e4011802200940148034804b004400280030276001c00480611caa00bc02b8175004a024c00d4035800e006e18d801a804b000416d80248023000400280030276002403080810022068c0438e5505b600bc02b8175012600960258025025607742d681f68023001c04b8011024d00a60008035000a00240308e5505be00bc02b874d004a13bc014805307c9009606e819d2ee6172c012403580020014004806101ba00fc72a874d05be067401780f702ea00d435784e9004900460008005000604ec03080491caa0b7c0ce802f25e6004433340498002000c0408007000a002403080dd0092395416d802f01e2015c036845d00c6021c066874d0266447a031c32100c604ccb0d406d815e3c02031d647008a0ed42a9817680930004002806101ba39541f282df05b603f49fd92f2805f0664003962101f648ca014c4e926d9001e0048006800b00240028007868e03fca64861b25e500160928007026606b4a0a809700c201141788173218a011c49683c3020a0f948c0816f09de0f4c4928029020e025c003804505e206b40b983c3218a04140028133000600bc0078080805f00bc0f18138805f01140944029812e049a007c45d02b5001e030855301ba003c0039223004623ec08981a6801f00b40078061000600a424c80f9005d00ce02281f2805f06cc0a883e48053000406e800f005a00a416b80610aa6000c07084c324460dec2dc9371016a3aca007c0610aa600b400480b111f6116a004c0010006025c06e82dd01ee4bcc1d0810b001201240079525000e00a4055809f16861222007c00101ba0b7497983a10216002405d890d006600bc001800f035e06340bf80f4801f000406e82dd25e60e8408580090176243400185530201002600082dd25e60e84015828f1ca2039c2ba802f1e7a0694016952502c600440048389001d004607180df02e9003e0008063005a0b742ba806125e60e8406e8f3d02c6039c01781a52a4a015c015828f1ca20114001810b091617a40e881cd006600743d182e303fa025c1ef83b522ee04cc04583e7001e149c0d087f50fe620343ba87ff04b2004409a806d16e22ddc2e18b0c80db26d42c4406380020b7497983a11e7a04e2030c0630001015e0018097029202340a3817480ab043409e405380a6037407581f70b9a0e6490a80888093000416e95c925e500fe04b808d020900d6001809701ba037c02584890266077a014c0030139005618f80d48017002c88b8a7280170a5c0b840098002018c1f240018146002403f804702ae0d1c1e98029000201d40048047014601fc0ab834d069e036c01f80c3002a00d4732800b2a6d00560008009008e028c03f8157069a0d3c1f08097025e015c1b28061002900fe0008009008e028c03f8157069a0d3c04b803f025e015c1b2808b002900fe01480010146011c06d80351cca002c0428116805300040048047014601fc0ab834d069e000c08189108003028c00483e300020f840228097005201e403d921f250205540af817b047e22fa014c009008e028c03f8157068e025c01f8127002b00a400a8009008e028c03f8157068e011406d8003025204f40ad831901920932014c009008e028c03f8157068e0f4a00ac009008e011405180db00fe000c06880cf002a02b405980a71c1e01ca00ac0a300fe00240238157068e056c051800907c600040018097002a020422e8094802b028c06d80cf00fe00240238157068e011427a831b021a00a425b8014807f002402380a300fe055c1a6834f07c60f84215844d018618bc80440358bc60e7a004c0a301d20022005c02f01ba04b4b0780988013011c051807f01ba028c00485bb01b6002c02a80352782305491a82c5009100d6005839f00aa01b406e80a301b600241f183db000200d47798edf1dea00fc1e8836f08724ce4732811d2a6e38bc204913f0e521cbc82887b10fb640d41c78ffb109d00d6051800901b60374036800b00aa0f8c000839f01423af4753803507a239948259525023a54dc84c80b71c4d02860518009011e01b41f1800101ae0f6c0c1813703b60f140f18f271e4a10e4a02900d0e3202841d381650c963cb205bc1c9081203bc0ad405581ba054c00580550146036c1cf821124f200bc01982c705ee03840a581af0371015e017808f0422051c0a6400b814602dc29a800b21424bac0fa8056816f02dc051406d87c2))) (q (ReplayFast.packedGroup 5 0x16000800300d600140038003001e043400640078006003c08680070006003c00581e30d8a0b3c02d89a2801f000c0058011000a078c37f831f014a2154362800e8023000c00594550006002c00280110a0a078c37f813f10261e6416a831f0d2e004c079803700420362008c1e300225152009c855001f003c37b40119022204c3f28799255d000e001800b811e005a001c003001601140238bee8017011400c800b0102000c190804d1611002e022800b000600640478bf1000a05045fa800f064202e458481331761002e0058001000601140ed804d02d5002e001801d008a2c22001c01100160244000801b0026004400c800301020c844da401b811e002c00885bb00c2001403b4013811e0044088400b811e004408880190026023c008800b0642034c57f801b008e047a00dd1e1253628e2009c001026200460008013011e00445e2812701a62ed41c6801b003e011c5fb401f8d8a566c43f401b8c7e003cb348bf68023000400880130266011c5208b548023004c026808114820064009808f0022202c41483dd008e04cc5d940118dea16ec2df85c70b3a076402e822f0021004e002801f011e011c00d8bff17f621fc40588290cf618c409981190025007e000800517920e340998bb8803b0c8400cc047003a021c04d801900be01140418749000a01f200cc005008a023c0008083019e00641c68133019900660418095003201f4023809b10fe4a6c8f040198032011c04d4019810e006400ec08f01290066338800500362904022801880372ffc14e807c802f00ec00d81d9002e04e200dc03b06ca0074002806f008a2a640008a91010e04e4069801b151e0e349d28355207e011c54d401d803a0014037401d86ca01140238015063e4a3c032401b801e381c54d401995320a74041401382d20202004c001019e14149498ff50fc61174407804500b20312000c0610aa6002400d84cb188a0ea4262804700263e0409d817d0002006412e911e8037004c06e801b097600241cb83a90226430400f401b8012023c023804500c2154c00984c31f0204548608001115200640a28fc703e6059c898401991522d440094009808e01842a980dd005a002426186b303ae01842a980090986132c009816100320074015804e803301842a980090996038c06584c30026006430b4013800a004a008c0470021004e023808f008a00460848129029e049c5208138801f003c320808f0221003e0478641001e004c054400f8c7e003c3208011171e0c6404a40118c820c7c31f8011001f44f431880611266438c8f28343045e005c0078d052452050c72a40178c6208bc01840138dea) (q (ReplayFast.packedGroup 2 0xc7c06980070012000433880cf000a000c0238017018e04fc086807280130014047804700cd001e002804700d10016002800d008a001c04780be800f00340228005000e000c00580ad02660004067810d009a009c00480bc801b0c7c001400b800a000c00b81590029001e001831f008a001400183230081) (ReplayFast.packedGroup 0 0x450006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38073 : (runProg 6 (evenMask 217) (s38073,get4 s38073 0) p38073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h91 h100 h111 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z938 u3 3) u27 27),(R (R Z4798 u76 76) u90 90),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1924,(R Z5417 u90 90),Z1924,Z1924⟩,⟨(R u116 Z2694 116),Z6698,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4026 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1161 71),(R Z5067 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),Z5610,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2908,Z7113,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4290 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5198 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2252,Z5814,Z2252,Z2252⟩,⟨(R u111 Z3257 111),Z7479,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5329 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2453 111),Z6318,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3525,Z7808,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u53 53),(R Z4831 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1960,Z5537,Z1960,Z1960⟩,⟨(R (R u117 Z2766 117) u125 125),Z6903,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4154 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R (R Z5087 u84 84) u90 90),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z5629,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z7202,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u3 3),Z4379,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5233,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2285 100),Z6030,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3357,Z7517,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R u100 Z1749 100),(R Z5347 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2515 57),Z6402,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1087 30),(R Z4866 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1996 7),Z5557,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,Z6966,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),Z4215,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5121 u84 84),Z1235,Z1235⟩,⟨Z2180,Z5715,Z2180,Z2180⟩,⟨(R u57 Z3020 57),(R Z7253 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1589,Z5267,Z1589,Z1589⟩,⟨(R Z2346 u125 125),Z6126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,Z7557,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5376 u90 90),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6494 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z3978 u76 76) u84 84),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1124 u94 94),(R Z4889 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2050,Z5576,Z2050,Z2050⟩,⟨(R u117 Z2862 117),Z7049,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4260 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1374 91),(R Z5159 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2222 111),Z5772,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7404,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4451,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1640,Z5287,Z1640,Z1640⟩,⟨(R u111 Z2433 111),Z6214,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3472,(R Z7633 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z877,(R Z4778 u76 76),Z877,Z877⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5395 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2642 116),Z6574,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4817 u76 76),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1937,Z5513,Z1937,Z1937⟩,⟨(R u116 Z2703 116),Z6887,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4038 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1169 71),(R Z5072 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z5615,Z2080,Z2080⟩,⟨(R u116 Z2916 116),(R Z7132 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z443,(R Z4295 u90 90),Z443,Z443⟩,⟨Z1485,(R Z5202 u90 90),Z1485,Z1485⟩,⟨Z2261,Z5827,Z2261,Z2261⟩,⟨Z3319,Z7496,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4596,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5333 u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6346,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z4836 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z5543,Z1971,Z1971⟩,⟨(R (R u117 Z2771 117) u125 125),Z6920,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R Z5106 u84 84),Z1212,Z1212⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z7210,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4386,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1569,Z5238,Z1569,Z1569⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6050,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3375,(R Z7526 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z783,Z4666,Z783,Z783⟩,⟨(R u100 Z1753 100),(R Z5363 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1099 u54 54),(R Z4873 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2013 71),Z5561,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2842,(R Z6982 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),Z4226,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5138 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2187,Z5745,Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z7302,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,Z4419,Z615,Z615⟩,⟨Z1594,Z5271,Z1594,Z1594⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6150,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4759 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1796 100),(R Z5381 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2589 116),Z6510,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3671⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R Z3986 u76 76) u90 90),(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1129,(R Z4896 u76 76),Z1129,Z1129⟩,⟨(R u100 Z2057 100),Z5585,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2866 117),Z7078,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z387,(R Z4270 u90 90),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z5171 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2228 111),Z5777,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u116 Z3117 116),Z7410,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z685 78),Z4463,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5292,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u111 Z2438 111),Z6242,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3498,(R Z7689 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z4783 u76 76),Z887,Z887⟩,⟨Z1873,(R Z5400 u90 90),Z1873,Z1873⟩,⟨(R u116 Z2646 116),Z6606,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z4821 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5518,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6891 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4122 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1175 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5619,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z7147,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4306 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5207 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),Z5841,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3328,(R Z7502 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4616,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),(R Z5338 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u111 Z2485 111),(R Z6362 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z4854 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z5548,Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6946,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R Z5110 u84 84),Z1224,Z1224⟩,⟨(R (R Z2157 u46 46) u58 58),Z5642,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4392,Z547,Z547⟩,⟨(R u91 Z1580 91),Z5242,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u111 Z2322 111),Z6074,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z798 78),Z4675,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1757,(R Z5367 u90 90),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z4878 u76 76),Z1108,Z1108⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5566,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R Z2851 u53 53),(R Z6995 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4235,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1296,(R Z5149 u84 84),Z1296,Z1296⟩,⟨Z2198,Z5755,Z2198,Z2198⟩,⟨(R u121 Z3055 121),(R Z7343 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z625,Z4435,Z625,Z625⟩,⟨Z1603,Z5276,Z1603,Z1603⟩,⟨(R u126 Z2391 126),Z6178,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4766 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),(R Z5385 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2599 116),(R Z6534 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3996 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4903 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),Z5600,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z404 1),(R Z4275 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1387 91),(R Z5180 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2234 111),Z5791,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u126 Z3207 126),Z7419,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4530,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1666 1),Z5300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2443 111),Z6270,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5405 u90 90),Z1899,Z1899⟩,⟨Z2651,Z6634,Z2651,Z2651⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4827 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,(R (R Z5082 u84 84) u90 90),Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z5624,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z7188,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4311 u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5227,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2276 100),Z5852,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4642,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1741 100),(R Z5343 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2498,Z6378,Z2498,Z2498⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,(R Z4861 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5552,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z6954,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4200,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),(R Z5116 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2166,Z5651,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7243,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z553,Z4398,Z553,Z553⟩,⟨(R u91 Z1584 91),Z5259,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u111 Z2332 111),Z6098,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3388,Z7546,Z3388,Z3388⟩⟩,⟨⟨(R Z809 u76 76),Z4703,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1779,(R Z5372 u90 90),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6462,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z4884 u76 76),Z1115,Z1115⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u117 Z2855 117),Z7040,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4250,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1369 91),(R Z5155 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2215 u47 47),Z5767,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7388,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4443,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨(R u111 Z2429 111),Z6198,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z864,(R Z4771 u76 76),Z864,Z864⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5390 u90 90),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5062 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5606,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7097 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4284 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R Z5192 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,Z5800,Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7449 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4556,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2449 111),Z6302,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3517,(R Z7743 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4793 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1909 117),(R Z5410 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2657,Z6658,Z2657,Z2657⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u3 3),(R Z4813 u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1925,Z5510,Z1925,Z1925⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6884,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z270,(R Z4028 u76 76),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5068 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z5611,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2910 116),(R Z7118 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4291 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5199 u90 90),Z1447,Z1447⟩,⟨Z2254,Z5817,Z2254,Z2254⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7491 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4583,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5330 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6322,Z2454,Z2454⟩,⟨Z3527,Z7845,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1047 u53 53),(R Z4832 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R (R u117 Z2767 117) u125 125),Z6905,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z5102 u84 84),Z1206,Z1206⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7203,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z4380,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5234,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2291 u76 76),Z6034,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨Z777,Z4655,Z777,Z777⟩,⟨(R u100 Z1750 100),(R Z5349 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2516 57),Z6406,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z4867 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5558,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2832,(R Z6972 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z333 71),Z4219,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5122 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z5716,Z2183,Z2183⟩,⟨(R u57 Z3021 57),(R Z7256 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4415,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1590 91),Z5268,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2377 126),(R Z6130 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z7560,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4754 u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u3 3),(R Z5377 u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6498,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R Z3979 u76 76) u84 84),(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨(R Z1126 u94 94),(R Z4891 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u36 36),Z5579,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2863 117),Z7068,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4262 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1375 91),(R Z5163 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z5773,Z2224,Z2224⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7405,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4458,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1649,Z5289,Z1649,Z1649⟩,⟨(R u111 Z2434 111),Z6218,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3488,Z7638,Z3488,Z3488⟩⟩,⟨⟨Z879,(R Z4779 u76 76),Z879,Z879⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5396 u90 90),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2643 116),Z6582,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z4818 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5514,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6888,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4042 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1171 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5616,Z2083,Z2083⟩,⟨(R u116 Z2917 116),(R Z7133 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z454,(R Z4302 u90 90),Z454,Z454⟩,⟨Z1487,(R Z5203 u90 90),Z1487,Z1487⟩,⟨(R Z2264 u36 36),Z5831,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3321,Z7497,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4598,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R Z5334 u90 90),Z1718,Z1718⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6350,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z4837 u76 76),Z1054,Z1054⟩,⟨Z1972,Z5544,Z1972,Z1972⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6926,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4178 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5107 u84 84),Z1217,Z1217⟩,⟨Z2140,Z5638,Z2140,Z2140⟩,⟨(R u121 Z2956 121),Z7211,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4387,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1574 u27 27),Z5239,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6058,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3376,(R Z7527 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z787 78),Z4667,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u100 Z1754 100),(R Z5364 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z4874 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5563,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2843,Z6987,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5140 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z5750,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z7315,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4427,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1595,Z5272,Z1595,Z1595⟩,⟨(R u126 Z2386 126),Z6154,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z7583,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4761 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),(R Z5382 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2590 116),Z6514,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3672⟩⟩,⟨⟨⟨Z194,(R (R Z3988 u76 76) u90 90),Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z4897 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z5586,Z2058,Z2058⟩,⟨Z2868,Z7082,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R Z5172 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z5782,Z2230,Z2230⟩,⟨(R Z3120 u128 128),Z7412,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4466,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5296,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2439 111),Z6246,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3500,(R Z7690 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z888,(R (R Z4785 u76 76) u90 90),Z888,Z888⟩,⟨Z1893,(R Z5401 u90 90),Z1893,Z1893⟩,⟨(R u116 Z2647 116),Z6610,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R Z4823 u76 76),Z971,Z971⟩,⟨Z1951,Z5519,Z1951,Z1951⟩,⟨(R u117 Z2746 117),Z6892,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z292,(R (R Z4126 u84 84) u90 90),Z292,Z292⟩,⟨Z1182,(R (R Z5079 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5620,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4307 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5222,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2271,Z5842,Z2271,Z2271⟩,⟨Z3335,Z7503,Z3335,Z3335⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4627,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1736 u36 36),(R Z5339 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u111 Z2487 111),Z6366,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4857 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5549,Z1976,Z1976⟩,⟨(R u126 Z2809 126),(R Z6949 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4192 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R Z5112 u84 84),Z1228,Z1228⟩,⟨(R (R Z2159 u46 46) u58 58),Z5644,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7223,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4394,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1581,Z5244,Z1581,Z1581⟩,⟨(R u111 Z2323 111),Z6078,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3384,Z7534,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z799 78),Z4682,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1758,(R Z5368 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z4881 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z5567,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2852 117),(R Z6996 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4243,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u30 Z1305 30),(R Z5150 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2204,Z5758,Z2204,Z2204⟩,⟨(R u121 Z3056 121),Z7348,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4439,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1606,Z5278,Z1606,Z1606⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6182,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4767 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1846 100),(R Z5387 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2602 116),(R Z6538 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5602,Z2064,Z2064⟩,⟨Z2888,Z7089,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),(R Z4278 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),(R Z5181 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2239,Z5793,Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7445 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4535,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2444 111),Z6278,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3506,Z7723,Z3506,Z3506⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4790 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5406 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,Z6638,Z2652,Z2652⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4828 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1955,Z5534,Z1955,Z1955⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4138 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R Z5083 u84 84) u90 90),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7192 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z497,Z4370,Z497,Z497⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5228,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2279 100),Z5861,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5344 u90 90),Z1743,Z1743⟩,⟨(R Z2506 u128 128),Z6382,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u30 Z1078 30),(R Z4862 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1987 7),Z5553,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6955,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,(R Z5117 u84 84),Z1232,Z1232⟩,⟨Z2171,Z5652,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7244,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u4 Z555 4),Z4399,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1585 91),Z5260,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u111 Z2334 111),Z6102,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3390,Z7547,Z3390,Z3390⟩⟩,⟨⟨Z811,Z4707,Z811,Z811⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5373 u90 90),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2560,Z6466,Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z4886 u76 76),Z1118,Z1118⟩,⟨Z2038,Z5572,Z2038,Z2038⟩,⟨Z2856,Z7042,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z362 71),Z4251,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1370 91),(R Z5156 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2216 111),Z5768,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7398,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4446,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5284,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u111 Z2430 111),Z6202,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3469,(R Z7596 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z866,(R Z4774 u76 76),Z866,Z866⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5391 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2634 u52 52),(R Z6554 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4015 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5063 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z5607,Z2070,Z2070⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7102,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1392 91),(R Z5194 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2246,Z5801,Z2246,Z2246⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7452 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4564,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1695 65),Z5310,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2450 111),Z6306,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3519,(R Z7749 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4794 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R Z5411 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z6670,Z2658,Z2658⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z941 u3 3) u27 27),(R Z4815 u76 76),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1928,Z5511,Z1928,Z1928⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6885,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4030 u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u71 Z1165 71),(R Z5070 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2075 100),Z5612,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2911 116),Z7123,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z436,(R Z4292 u90 90),Z436,Z436⟩,⟨(R u30 Z1450 30),(R Z5200 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2255,Z5818,Z2255,Z2255⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5331 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6330,Z2472,Z2472⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u53 53),(R Z4833 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1966,Z5541,Z1966,Z1966⟩,⟨(R (R u117 Z2769 117) u125 125),Z6906,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4166 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1207,(R Z5104 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2128 121),Z5631,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7204,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4382,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨Z3372,(R Z7523 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z779 u14 14),Z4656,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u100 Z1751 100),(R Z5350 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2521 57),(R Z6410 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1090 30),(R Z4869 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2010 71),Z5559,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,Z6976,Z2833,Z2833⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5124 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2185,Z5736,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7283,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4416,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u91 Z1591 91),Z5269,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2380 126),Z6138,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4755 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1792 100),(R Z5379 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),(R Z3982 u76 76),(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨(R Z1127 u94 94),(R Z4892 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),Z5580,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2864 117),(R Z7072 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1376 91),(R Z5165 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7406,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4459,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5290,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u111 Z2435 111),Z6230,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨Z882,(R Z4781 u76 76),Z882,Z882⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5397 u90 90),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u116 Z2644 116),Z6586,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R Z4819 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5515,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6889,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z289,(R Z4043 u76 76),Z289,Z289⟩,⟨(R u71 Z1172 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5617,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2920,(R Z7136 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z456,(R Z4303 u90 90),Z456,Z456⟩,⟨Z1490,(R Z5205 u90 90),Z1490,Z1490⟩,⟨(R Z2266 u36 36),Z5838,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3323,Z7500,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5335 u90 90),Z1729,Z1729⟩,⟨(R (R Z2480 u46 46) u64 64),Z6354,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4850 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z5545,Z1973,Z1973⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6932,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5108 u84 84),Z1222,Z1222⟩,⟨Z2145,Z5640,Z2145,Z2145⟩,⟨(R u121 Z2957 121),Z7216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4390,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1578 u27 27),Z5240,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,(R Z7530 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z788 78),Z4668,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1755,(R Z5365 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z4875 u76 76),Z1105,Z1105⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5564,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R Z2848 u53 53),Z6988,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z338 7),Z4230,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5142 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R u121 Z3047 121),(R Z7322 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4431,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1597 91),Z5274,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2388 126),Z6166,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7584,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4762 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1799 100),(R Z5383 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2596,Z6518,Z2596,Z2596⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4901 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,Z5598,Z2059,Z2059⟩,⟨Z2869,Z7083,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z5176 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2232 111),Z5786,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4467,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R u111 Z2440 111),Z6250,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z897,(R (R Z4786 u76 76) u90 90),Z897,Z897⟩,⟨(R Z1894 u53 53),(R Z5402 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2648 116),Z6614,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3784,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z973 4),(R Z4824 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,Z5520,Z1952,Z1952⟩,⟨(R u117 Z2749 117),Z6893,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4127 u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1191,(R (R Z5080 u84 84) u90 90),Z1191,Z1191⟩,⟨(R u121 Z2112 121),Z5622,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),Z7158,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4308 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5224,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z5846,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3337,Z7507,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),Z4631,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1739 100),(R Z5341 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u111 Z2489 111),Z6370,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z4858 u76 76),Z1070,Z1070⟩,⟨Z1977,Z5550,Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z6950,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4198,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z5113 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5645,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7227,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z550,Z4395,Z550,Z550⟩,⟨Z1582,Z5245,Z1582,Z1582⟩,⟨(R u111 Z2325 111),Z6082,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z800 78),Z4686,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1763,(R Z5370 u90 90),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6450,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3882,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1112,(R Z4882 u76 76),Z1112,Z1112⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5569,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u117 Z2853 117),Z7038,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4246,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5151 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u47 47),Z5759,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7357 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4440,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u30 Z1608 30),Z5279,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6190,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4768 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5388 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2611,(R Z6542 u28 28),Z2611,Z2611⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5059 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5603,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7090,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4279 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1389 91),(R Z5182 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,Z5795,Z2242,Z2242⟩,⟨Z3211,(R Z7446 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4551,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1689 65),Z5302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2446 111),Z6294,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3510,(R Z7736 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4791 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),(R Z5407 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,Z6650,Z2655,Z2655⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4829 u76 76),Z1023,Z1023⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4146 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,(R (R Z5085 u84 84) u90 90),Z1200,Z1200⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,Z4371,Z500,Z500⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5229,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2280,Z5868,Z2280,Z2280⟩,⟨Z3353,Z7515,Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4644,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1744,(R Z5345 u90 90),Z1744,Z1744⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,Z3608⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z4863 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5554,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6958,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5118 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2175,Z5712,Z2175,Z2175⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u4 Z557 4),Z4403,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1586 91),Z5261,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u111 Z2336 111),Z6114,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3412,Z7551,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5374 u90 90),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2570,Z6470,Z2570,Z2570⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3903 u84 84),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,(R Z4887 u76 76),Z1121,Z1121⟩,⟨Z2044,Z5574,Z2044,Z2044⟩,⟨Z2859,(R Z7043 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z363 71),(R Z4258 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),(R Z5157 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,Z5769,Z2219,Z2219⟩,⟨Z3071,Z7400,Z3071,Z3071⟩⟩,⟨⟨Z644,Z4447,Z644,Z644⟩,⟨Z1637,Z5285,Z1637,Z1637⟩,⟨(R u111 Z2431 111),Z6206,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3470,Z7607,Z3470,Z3470⟩⟩,⟨⟨Z868,(R Z4775 u76 76),Z868,Z868⟩,⟨(R u100 Z1855 100),(R Z5392 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2635 u52 52),(R Z6566 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨Z247,(R Z4016 u76 76),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5065 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5608,Z2071,Z2071⟩,⟨(R u116 Z2905 116),Z7103,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4287 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1393 91),(R Z5195 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2248,Z5804,Z2248,Z2248⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7456,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4566,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5311,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2451 111),(R Z6310 u28 28),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3521,(R Z7759 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z917,(R (R Z4796 u76 76) u90 90),Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z5415 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6674,Z2659,Z2659⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z942 u3 3) u27 27),(R Z4816 u76 76),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1931,Z5512,Z1931,Z1931⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6886,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z286,(R Z4031 u76 76),Z286,Z286⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z5614,Z2076,Z2076⟩,⟨Z2914,Z7124,Z2914,Z2914⟩⟩,⟨⟨Z440,(R Z4294 u90 90),Z440,Z440⟩,⟨Z1461,(R Z5201 u90 90),Z1461,Z1461⟩,⟨Z2258,Z5822,Z2258,Z2258⟩,⟨Z3318,Z7495,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4586,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5332 u90 90),Z1706,Z1706⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6334,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z4835 u76 76),Z1051,Z1051⟩,⟨Z1969,Z5542,Z1969,Z1969⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5105 u84 84),Z1210,Z1210⟩,⟨Z2131,Z5632,Z2131,Z2131⟩,⟨(R u121 Z2953 121),(R Z7205 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4383,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1557,Z5237,Z1557,Z1557⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6046,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3373,(R Z7524 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z780 u14 14),Z4662,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1752 100),(R Z5351 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2522 57),Z6414,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1093 30),(R Z4870 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5560,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z2834,Z6978,Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4223,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5126 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2186,Z5742,Z2186,Z2186⟩,⟨(R u57 Z3030 57),Z7286,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨(R u91 Z1592 91),Z5270,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2382 126),Z6142,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4758 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1793 100),(R Z5380 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),(R Z3983 u76 76),(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨(R Z1128 u94 94),(R Z4893 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),Z5584,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2865 117),Z7077,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4264 u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1377 91),(R Z5166 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2226 111),Z5776,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u116 Z3106 116),Z7407,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4462,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5291,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u111 Z2437 111),Z6238,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3495,Z7678,Z3495,Z3495⟩⟩,⟨⟨Z885,(R Z4782 u76 76),Z885,Z885⟩,⟨Z1871,(R Z5398 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2645 116),Z6602,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R Z4820 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5516,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6890,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4046 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1174 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2923 116),Z7146,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4304 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5206 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2269,Z5840,Z2269,Z2269⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4603,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u36 36),(R Z5337 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u111 Z2482 111),Z6358,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z4851 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,Z5546,Z1974,Z1974⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6936 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4190 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R Z5109 u84 84),Z1223,Z1223⟩,⟨Z2151,Z5641,Z2151,Z2151⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4391,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1579 u27 27),Z5241,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6066,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3380,Z7532,Z3380,Z3380⟩⟩,⟨⟨Z794,Z4670,Z794,Z794⟩,⟨Z1756,(R Z5366 u90 90),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6430,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z4877 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5565,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2850,(R Z6993 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4231,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u30 Z1294 30),(R Z5148 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2197,Z5754,Z2197,Z2197⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7338,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4432,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1598 91),Z5275,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6174,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3434,(R Z7588 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4765 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5384 u90 90),Z1817,Z1817⟩,⟨(R u116 Z2598 116),Z6530,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3995 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4902 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),Z5599,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2876,Z7084,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5178 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2233 111),Z5788,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u126 Z3205 126),Z7418,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4523,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1663 1),Z5298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2441 111),Z6258,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z909,(R (R Z4788 u76 76) u90 90),Z909,Z909⟩,⟨(R Z1897 u53 53),(R Z5403 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2649 116),Z6626,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z976 4),(R Z4825 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1953,Z5532,Z1953,Z1953⟩,⟨(R u117 Z2755 117),Z6894,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z296,(R Z4134 u84 84),Z296,Z296⟩,⟨Z1193,(R (R Z5081 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z5623,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z7163,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4310 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z5225,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨Z3341,Z7508,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4640,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1740 100),(R Z5342 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2495,Z6374,Z2495,Z2495⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z1076,(R Z4859 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5551,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),Z6952,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4199,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),(R Z5114 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5650,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7238 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u4 Z551 4),Z4396,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1583,Z5246,Z1583,Z1583⟩,⟨Z2326,Z6086,Z2326,Z2326⟩,⟨Z3386,Z7541,Z3386,Z3386⟩⟩,⟨⟨Z804,Z4699,Z804,Z804⟩,⟨Z1765,(R Z5371 u90 90),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6454 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z4883 u76 76),Z1114,Z1114⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u117 Z2854 117),Z7039,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1368 91),(R Z5154 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2212 u47 47),Z5760,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3058 121),Z7365,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4442,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u30 Z1609 30),Z5280,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u111 Z2428 111),(R Z6194 u28 28),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z859,(R Z4770 u76 76),Z859,Z859⟩,⟨(R u100 Z1849 100),(R Z5389 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2613,(R Z6546 u28 28),Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5060 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),Z5605,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7096,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4283 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z5191 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2243,Z5796,Z2243,Z2243⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7448 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4554,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5304,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2448 111),Z6298,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3512,(R Z7742 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z5409 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,Z6654,Z2656,Z2656⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z4830 u76 76),Z1044,Z1044⟩,⟨Z1959,Z5536,Z1959,Z1959⟩,⟨(R u117 Z2764 117),Z6900,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4150 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,(R (R Z5086 u84 84) u90 90),Z1203,Z1203⟩,⟨(R u121 Z2123 121),Z5627,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7198,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4372,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5232,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2282 100),Z5872,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4650,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1746,(R Z5346 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6398,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R Z4865 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5556,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5119 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2177,Z5714,Z2177,Z2177⟩,⟨(R u57 Z3019 57),(R Z7252 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z559,Z4411,Z559,Z559⟩,⟨Z1588,Z5266,Z1588,Z1588⟩,⟨Z2339,Z6118,Z2339,Z2339⟩,⟨Z3413,Z7556,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4751 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5375 u90 90),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6490,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3955,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R Z4888 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2045,Z5575,Z2045,Z2045⟩,⟨Z2860,Z7048,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z364 71),(R Z4259 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1373 91),(R Z5158 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2220 111),Z5771,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7401 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4450,Z651,Z651⟩,⟨Z1638,Z5286,Z1638,Z1638⟩,⟨(R u111 Z2432 111),Z6210,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3471,Z7623,Z3471,Z3471⟩⟩,⟨⟨Z875,(R Z4777 u76 76),Z875,Z875⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5394 u90 90),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2640 116),Z6570,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3708⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4022 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5066 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z5609,Z2072,Z2072⟩,⟨Z2907,Z7107,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4288 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R Z5197 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2249,Z5810,Z2249,Z2249⟩,⟨(R u111 Z3254 111),Z7470,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z705,Z4571,Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5327 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2452 111),Z6314,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3524,Z7787,Z3524,Z3524⟩⟩,⟨⟨Z921,(R (R Z4797 u76 76) u90 90),Z921,Z921⟩,⟨Z1919,(R Z5416 u90 90),Z1919,Z1919⟩,⟨Z2665,Z6686,Z2665,Z2665⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38073 ok38073)
