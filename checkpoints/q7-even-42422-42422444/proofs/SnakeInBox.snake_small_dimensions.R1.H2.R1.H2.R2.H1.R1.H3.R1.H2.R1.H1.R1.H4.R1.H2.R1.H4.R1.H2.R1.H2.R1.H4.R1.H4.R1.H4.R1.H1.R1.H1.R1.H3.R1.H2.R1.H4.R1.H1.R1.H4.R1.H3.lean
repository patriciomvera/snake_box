import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s37182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 909811794104107034) (lf 57349)) (node (lf 11208532131) (lf 918839882200645643) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 7822338316140471222316) (lf 141300197744825) (lf 141300197744825)) (node (lf 140202833862875) (lf 134702523793446) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1138699) (lf 3244363) (lf 7674701312056231444522) (lf 1138699)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 14027382981) (lf 8486511179185817124916) (lf 14027382981) (lf 14027382981)) (node (lf 108203214755541699262988326) (lf 7010555456314998652936) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219409) (lf 3506559) (lf 8781541999571487998020) (lf 5436219409)) (node (lf 11879702701) (lf 119860458373196) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1026937269984591930) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 810742494416699403) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 918820090991296540) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9371972922318135263308) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310257855) (lf 828752501456273430) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597573) (lf 3195179) (lf 7305766427282834440228) (lf 1597573)) (node (lf 55528894275589) (lf 1026932871938015243) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 134703463465030) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 112710479126669) (lf 3391835) (lf 101166881767472) (lf 112710479126669)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 8043645207327418089526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 197919140266084) (lf 7674755336560062316552) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 12013707411) (lf 475147) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 136353804124246) (lf 3691405347) (lf 3691405347)) (node (lf 14027432081) (lf 7822338327135587500096) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 7305766414088694906892) (lf 2007221) (lf 2007221))) (node (node (lf 1946329101) (lf 1144008871808172043) (lf 1946329101) (lf 1946329101)) (node (lf 16711622837) (lf 9150503880653881835548) (lf 16711622837) (lf 16711622837)) (node (lf 2040033) (lf 8486511197877514797142) (lf 2040033) (lf 2040033)) (node (lf 17248821441) (lf 855785094336987158) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 7453250308979743342630) (lf 2483134469)) (node (lf 125906229436549) (lf 981902372551442443) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702276) (lf 981883680853540916) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913024035) (lf 134704133898320) (lf 6913024035) (lf 6913024035))) (node (node (lf 385035) (lf 3178857) (lf 891817192172601406) (lf 385035)) (node (lf 846773498580123812) (lf 12214288438) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448781) (lf 8043744286519220420662) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291535) (lf 7674512144379207122956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339626131) (lf 15033524320) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 139654620758136) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7674521155976508391444) (lf 17114783975) (lf 17114783975))) (node (node (lf 253975) (lf 1144013269854748683) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 9371972895929856196636) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 9150621013826612281444) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 936831192845123606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3440961) (lf 8781541983078813581350) (lf 73735)) (node (lf 11879637157) (lf 1026943867054456843) (lf 11879637157) (lf 11879637157)) (node (lf 47834057990211) (lf 8265060178308352278580) (lf 47834057990211) (lf 47834057990211)) (node (lf 7047258181) (lf 7453178234893030866952) (lf 7047258181) (lf 7047258181))) (node (node (lf 1433735) (lf 3506547) (lf 1071967774337515594) (lf 1433735)) (node (lf 11879702699) (lf 15033172026) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 954868679756480570) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 828747003226963980) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 810733698323546123) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 7896017197248293535772) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 8412670172889455689804) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 909828289731313684) (lf 2105565) (lf 2105565))) (node (node (lf 6510092319) (lf 1144014369366392843) (lf 6510092319) (lf 6510092319)) (node (lf 140200686117039) (lf 8412535047308448284716) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034767) (lf 1103463281961631756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 7453277323980437848090) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3277089) (lf 7453232293481722200100) (lf 548869)) (node (lf 11476983971) (lf 981890277923356683) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231151792) (lf 9150503889449974857772) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202833862815) (lf 134702523826218) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 614411) (lf 3244369) (lf 7674737340853250474026) (lf 614411)) (node (lf 10994466657705893576714) (lf 126454307012636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027382921) (lf 9372062981116543303732) (lf 14027382921) (lf 14027382921)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 10469212171) (lf 8781587036667273412678) (lf 11879456905)) (node (lf 1450157) (lf 136353133035596) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 1008926169741606970) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 8191120057635816423436) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 94567328596012) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1026906483658801180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 8412697198885266473044) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061708849987774) (lf 7674584207470803320854) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1335435) (lf 3326251) (lf 7453367401470543560740) (lf 1335435)) (node (lf 12148056227) (lf 1117004867103031372) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 9371972904725949218860) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818512) (lf 1103489673596534846) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 112711552835717) (lf 3162463) (lf 7674701315354766327856) (lf 112711552835717)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (node (lf 14698520779) (lf 9150449851752004452406) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 8781650052977196253192) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161207443) (lf 12886040640) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (node (lf 15101206673) (lf 8412634137495366893632) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 7453376395475658784780) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186381) (lf 98965106671668) (lf 103914386186381) (lf 103914386186381)) (node (lf 32439015923739) (lf 8486457122796149047324) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 999900282413105174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 882806693175001126) (lf 4630814725)) (node (lf 56628540203047) (lf 1035945571099918422) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 1144013269854797876) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 6051162634893771505672) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 3342697) (lf 104465953521726) (lf 647199)) (node (lf 846773498580074636) (lf 117659958689846) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 9371909859828724056118) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 5682272791614206427148) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117108525670533) (lf 15301959780) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 7084324429206577840156) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569923) (lf 9150566950839874437184) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 6493947549655459119124) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 918834384642424839) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 7527082324569524437036) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1103463281693196296) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3457347) (lf 936839988938145830) (lf 1122439)) (node (lf 11879637129) (lf 1117018060974129252) (lf 11879637129) (lf 11879637129)) (node (lf 12027664488512300269574) (lf 8265096207105371308084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 134155788370116) (lf 7231862342004387381256) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1695919) (lf 3424633) (lf 122058139566174) (lf 1695919)) (node (lf 11745452199) (lf 17046683706) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1026926274868150330) (lf 6375989323) (lf 6375989323)) (node (lf 17248936145) (lf 8191048000041778364428) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615985488019) (lf 963856091224653852) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 8486313007608072929308) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 8043744298613848326220) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 7674737328758622568468) (lf 1810621) (lf 1810621))) (node (node (lf 1297071879068286992) (lf 117656804573242) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 864796144030826654) (lf 954857684640153644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 1103496267847827476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 909828290133966874) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 7010555471708161441828) (lf 286739)) (node (lf 15235113123) (lf 1026926274868150283) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 9150539918246993887276) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1103486374122078256) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3391829) (lf 8191264189316566958122) (lf 1663115)) (node (lf 11745468587) (lf 100067101294636) (lf 11745468587) (lf 11745468587)) (node (lf 1613961) (lf 963870381587251254) (lf 1613961) (lf 1613961)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 12080021511) (lf 8191291228506517274698) (lf 1204243)) (node (lf 1581233) (lf 125358553464916) (lf 1581233) (lf 1581233)) (node (lf 1513262256791076880) (lf 1035951066443415610) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023603) (lf 7453277316283856453644) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 963864887586111532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761493) (lf 9371954912317672259668) (lf 1761493) (lf 1761493)) (node (lf 2105599) (lf 8191102048734865047574) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1597603) (lf 3260721) (lf 891802893152731172) (lf 1597603)) (node (lf 12148121765) (lf 1008922871206674439) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 134702925938750) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7453376415266868084784) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 116560312827956) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 8043699250522946633782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761194) (lf 6124985642184786214924) (lf 15973761194) (lf 15973761194))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 126458870415456) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5704933443) (lf 7896161332227578953792) (lf 5704933443) (lf 5704933443)) (node (lf 8523800631) (lf 8781541968785162420236) (lf 8523800631) (lf 8523800631))) (node (node (lf 846763051944411276) (lf 918833289358835764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 8412679153700431380508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 9150612001129799385178) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 999900283486847014) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 1008926169741606923) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369674949) (lf 8043645206227906461748) (lf 15369674949) (lf 15369674949)) (node (lf 1859779) (lf 7453151213295266594824) (lf 1859779) (lf 1859779))) (node (node (lf 1187975) (lf 3285391) (lf 909835988728627270) (lf 1187975)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 9371927874227233570870) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 7010438364923710062604) (lf 2089199) (lf 2089199))) (node (node (lf 954848892909928580) (lf 16644104312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 8264916049926136627228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 9150611986836148224064) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161192) (lf 6272631656766815633428) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375858207) (lf 981884783385329718) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 8412526040109193527340) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1103478674856214536) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 7231889373497756303386) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3162439) (lf 7674638261661448142890) (lf 1122313)) (node (lf 12416491657) (lf 1144039659006836836) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 8412679166894570913844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455))) (node (node (lf 139277) (lf 3539321) (lf 7674737351848366751806) (lf 139277)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 954875276826345530) (lf 7449862223) (lf 7449862223)) (node (lf 17181819088) (lf 6272640659568023879692) (lf 17181819088) (lf 17181819088))) (node (node (lf 819742003734659206) (lf 981870489734168604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 7527091322972686172188) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 8265123241897275113548) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563640414) (lf 909808495569223700) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1335331) (lf 123151745237003) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 7527136367765052981292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364451407) (lf 1103496267982045206) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7453340374375221149722) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 891813892295540772) (lf 1106053)) (node (lf 55528357404707) (lf 981896874993221639) (lf 55528357404707) (lf 55528357404707)) (node (lf 6644392003) (lf 9150548925446248644652) (lf 6644392003) (lf 6644392003)) (node (lf 9371954918371161194702) (lf 1103503966308384816) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 891813893100847152) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 1116992771199549494) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108012517094375590) (lf 8191210127429340741640) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 12214255623) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 119861129461846) (lf 3691421747) (lf 3691421747)) (node (lf 1712335) (lf 1144039658134208570) (lf 1712335) (lf 1712335)) (node (lf 1108019663920054450) (lf 909828289194442764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1286173) (lf 1026915282369413164) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 7822338307344378200092) (lf 12953526455) (lf 12953526455)) (node (lf 2040023) (lf 8412697199984778100822) (lf 2040023) (lf 2040023)) (node (lf 17249018081) (lf 7674611229068567592982) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 909817291662245924) (lf 1409359877)) (node (lf 15369412773) (lf 1117009263874179083) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 8486322028001467220020) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 1103496271203270726) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 3514795) (lf 8191264192615101841456) (lf 253969)) (node (lf 103915728511141) (lf 125356405981236) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 9150503894947532996662) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 7010429357724455305228) (lf 827469) (lf 827469))) (node (node (lf 46732801187861) (lf 14630469643) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 136354743648356) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586627) (lf 8486457142587358347328) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 8781650055176219508748) (lf 17114800375) (lf 17114800375))) (node (node (lf 8117414155484147122316) (lf 1026919677798285323) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 8412724189696705167388) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 9150612004428334268512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7674755344256643710998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3309887) (lf 7453367402570055188518) (lf 13221666949)) (node (lf 12282355879) (lf 1117012562409111563) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 9371810779537410097204) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264549) (lf 7453160220494521352200) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302667) (lf 3359091) (lf 1071965575314260038) (lf 1302667)) (node (lf 7449468971) (lf 13690830906) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 9371972910223507357750) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 8781325796003048243212) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087519248516) (lf 17046683659) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 6715425576528734748700) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681532436) (lf 9372062987713613070400) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018103) (lf 6494019607249497178132) (lf 17249018103) (lf 17249018103))) (node (node (lf 12819095703) (lf 1026920779927552054) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608588390430) (lf 7527091331768779194412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 1103490769484300296) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8191120065332397817882) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145136138895364) (lf 3293511) (lf 101166479114282) (lf 145136138895364)) (node (lf 96768164659336) (lf 100066027552796) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503843527) (lf 8486484157588052852788) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365639) (lf 7231889363602151653384) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473609) (lf 3359103) (lf 8191264200311683235902) (lf 3288473609)) (node (lf 35737416605713) (lf 136352327729216) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 1035940071326974010) (lf 16040730831) (lf 16040730831)) (node (lf 17181573296) (lf 8191102043237306908684) (lf 17181573296) (lf 17181573296))) (node (node (lf 7896026205551422750854) (lf 1026906486276390940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 8412535038512355262492) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 8486511192379956658252) (lf 14967038103) (lf 14967038103)) (node (lf 141304358887615) (lf 828747003898052630) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2886000675) (lf 136347495383051) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 8265006130714777223212) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 1103489671851704356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 7674737332057157451802) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 8781559990880253329434) (lf 90117)) (node (lf 11476967587) (lf 954868679756480523) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 7896125292435443646508) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195679) (lf 1103486373450989606) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 106507) (lf 3342667) (lf 855777394668585002) (lf 106507)) (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630405) (lf 9371954894725486215220) (lf 1630405) (lf 1630405)) (node (lf 108203214782563297027211302) (lf 7231916385199915925512) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9731940489) (lf 3539327) (lf 7674755370644922777670) (lf 9731940489)) (node (lf 1450159) (lf 123158993305676) (lf 1450159) (lf 1450159)) (node (lf 16040714439) (lf 1144030862041055290) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 7010528436916257636364) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 819749693805658123) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 954848888547131420) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 9150621000632472748108) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773386943) (lf 7010501420816051503126) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3244331) (lf 7453340379872779288612) (lf 1204359)) (node (lf 10773132750418740527108) (lf 1026932874555457612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 9150593961442522431532) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 134704134553680) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112711552868493) (lf 3440987) (lf 7231979457584931782704) (lf 112711552868493)) (node (lf 3020251173) (lf 126455380754476) (lf 3020251173) (lf 3020251173)) (node (lf 120410416455883) (lf 8265006136212335362102) (lf 120410416455883) (lf 120410416455883)) (node (lf 197920146923622) (lf 8191264170624869285896) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 14161191059) (lf 1138746) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 139652339056726) (lf 3959840803) (lf 3959840803)) (node (lf 1843409) (lf 7896125303430559924288) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 7453340366678639755276) (lf 2023543) (lf 2023543))) (node (node (lf 1279038238836817932) (lf 1144008872681259052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711688377) (lf 9371864809538799108124) (lf 16711688377) (lf 16711688377)) (node (lf 136354475983060) (lf 9371972927815693402198) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162371) (lf 882806692101259286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 828759099599880230) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 981902375839809622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 1008905279020417076) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 1103512764549021776) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 3211625) (lf 909831590682116158) (lf 647179)) (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167947789) (lf 8265105215404137693238) (lf 5167947789) (lf 5167947789)) (node (lf 69826438291503) (lf 8191020978444014092300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995733) (lf 6641602571436743295004) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 9371909865326282195008) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 6051225691885624573972) (lf 17114783959) (lf 17114783959))) (node (node (lf 516127) (lf 100064618299446) (lf 516127) (lf 516127)) (node (lf 35738356244535) (lf 9371981903129110954012) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 9371981942711529554020) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 8781587010278994346006) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3506497) (lf 7674755353052736733222) (lf 188423)) (node (lf 12416508069) (lf 1117015860944044043) (lf 12416508069) (lf 12416508069)) (node (lf 56630151012419) (lf 8486421107193269551156) (lf 56630151012419) (lf 56630151012419)) (node (lf 7047258149) (lf 6272631650169745866760) (lf 7047258149) (lf 7047258149))) (node (node (lf 1695879) (lf 3252619) (lf 999913478834339920) (lf 1695879)) (node (lf 11879702695) (lf 15301640250) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 963875879145439290) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 7010456379322219577356) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777031044682629126) (lf 819740903148535836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 8043591149838238384156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 8486457149184428113996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 101165002719252) (lf 2105533) (lf 2105533))) (node (node (lf 6509797393) (lf 105557411708939) (lf 6509797393) (lf 6509797393)) (node (lf 140200686117023) (lf 9371765739143089799212) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701915) (lf 134702523580428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 7674638252865355120666) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3293473) (lf 6494019616045590200356) (lf 155659)) (node (lf 12013854883) (lf 1008911876090232839) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231119024) (lf 9371864818334892130348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610245099727) (lf 1103490771766001706) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155211) (lf 3260753) (lf 891806191687614506) (lf 1155211)) (node (lf 10994520702001000833034) (lf 136349911810076) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1630345) (lf 864791188308705334) (lf 1630345) (lf 1630345)) (node (lf 135805726941383) (lf 882806691161735176) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 10470121500) (lf 999907975907491910) (lf 14026940553)) (node (lf 106114751766673) (lf 139651667968076) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412365) (lf 1026940568519524410) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 765688909446594572) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 864785690750451723) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 1144000075715264540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 8412724220483030745172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708313116862) (lf 828753600967917590) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7674728330355460833316) (lf 1597579)) (node (lf 15369281699) (lf 1144026463994478599) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 9371981911925203976236) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1103490773108179006) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552966797) (lf 3277151) (lf 855780693203468336) (lf 112711552966797)) (node (lf 3288702989) (lf 12080070708) (lf 3288702989) (lf 3288702989)) (node (lf 13893198019) (lf 9371810780636921724982) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 5534689831825006821388) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 136354072559706) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8486421113790339317824) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7674737324360576057356) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 98959939239947) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629418) (lf 9150539909450900865052) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 101165136936982) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 891813892429758502) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1144031962157006934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295867589) (lf 7527136372163099492404) (lf 14295867589) (lf 14295867589)) (node (lf 1892579) (lf 6493884492663606050824) (lf 1892579) (lf 1892579))) (node (node (lf 647215) (lf 3162479) (lf 1071961177267748926) (lf 647215)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265123229802647207990) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 6051207673089068548108) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 8412724209487914467392) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 828747003763834900) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596059) (lf 918834384642424843) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 7822230229749414133804) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 1103466580228128776) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7453232287984164061210) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3195205) (lf 7231916403891613597738) (lf 1237127)) (node (lf 12416508041) (lf 1117018059967332363) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 9371900851529957670964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788370084) (lf 7453223270889304653832) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 7674728344649111994430) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 112163071557696) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1035933474257109050) (lf 7449731147) (lf 7449731147)) (node (lf 17248936113) (lf 693631315408535564) (lf 17248936113) (lf 17248936113))) (node (node (lf 118208171532435) (lf 963856087935844363) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 9371756723147742019612) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 8486466156383682871372) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864720572) (lf 8781541973183208931348) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1297089471254331408) (lf 117653516009483) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 1144019871287656622) (lf 963864884029112364) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701855) (lf 1103503964429336596) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 936849887898239002) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 7453277329477995986980) (lf 548883)) (node (lf 8338730055520019054755) (lf 1144019866924613643) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 9371900847131911159852) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612319) (lf 1103489672657010736) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3424597) (lf 909820590197129258) (lf 1155085)) (node (lf 11611234467) (lf 11543199788) (lf 11611234467) (lf 11611234467)) (node (lf 1712265) (lf 1008906378532044854) (lf 1712265) (lf 1712265)) (node (lf 1108016365720846534) (lf 101164197412872) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1543675923) (lf 12080701492) (lf 936859780147445834) (lf 1543675923)) (node (lf 1450129) (lf 126458065109076) (lf 1450129) (lf 1450129)) (node (lf 1513262256791060496) (lf 1144037459110920250) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795))) (node (node (lf 981871590655615114) (lf 981879282806915079) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288719541) (lf 8043645193033766928412) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711868629) (lf 9371972926716181774420) (lf 16711868629) (lf 16711868629)) (node (lf 17249067233) (lf 828755799991205910) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 8781541981979301953572) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1008922871206674443) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128323) (lf 7527091336166825705524) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821457) (lf 1103490773510832196) (lf 17248821457) (lf 17248821457))) (node (node (lf 7527046286980976582794) (lf 3408225) (lf 7674737344151785357360) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 6272559594774731063308) (lf 15973564586) (lf 15973564586))) (node (node (lf 29139004465171) (lf 14362402902) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8191264172823892541452) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 954862082686615563) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 8265123215508996046876) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350219) (lf 9371972930014716657754) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3211583) (lf 101166210678822) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1008926172627337306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295801989) (lf 8265006135112823734324) (lf 14295801989) (lf 14295801989)) (node (lf 1859747) (lf 6051207670890045292552) (lf 1859747) (lf 1859747))) (node (node (lf 1302673) (lf 3309935) (lf 936857586492899398) (lf 1302673)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 8412724203990356328502) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958095) (lf 7305586270103599759372) (lf 1958095) (lf 1958095))) (node (node (lf 954862087519248530) (lf 16643981323) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 8412490002516081475612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 186922681647172) (lf 9371972915721065496640) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 6493992585651732906004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671579287) (lf 981884783653765174) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672799) (lf 9371756731943835041836) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 134702523547656) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 7305676349792728727578) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3211591) (lf 891813892698193962) (lf 1188959098322862084)) (node (lf 12416589961) (lf 1144050654123114616) (lf 12416589961) (lf 12416589961)) (node (lf 14430036163) (lf 9371909858729212428340) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 7453232278088559411208) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 3187075) (lf 891817186803892286) (lf 3288473613)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 963882476215304250) (lf 14027448523) (lf 14027448523)) (node (lf 17181819056) (lf 828753600296828940) (lf 17181819056) (lf 17181819056))) (node (node (lf 963857191810515078) (lf 981870486713761803) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505339063) (lf 7896026204447548293148) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 8412697194487219961932) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884563640382) (lf 8781559987581718446100) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2617548835) (lf 125351036928011) (lf 2617548835) (lf 2617548835)) (node (lf 1144019320927797406) (lf 7822284272944942678060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364418639) (lf 134700241584150) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 8191210137324945391642) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 909828290805055524) (lf 1138821)) (node (lf 55528894275619) (lf 981896874993221643) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 8265123224305089069100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8265145767599913156766) (lf 134701986414640) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 909828291610361904) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 7527136373262611120182) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720617126) (lf 7453367386077380771848) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5570224147) (lf 12214919222) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 1117019159478976570) (lf 15101206733) (lf 15101206733)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053))) (node (node (lf 1946378261) (lf 1116987274648551468) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184567) (lf 8265060165114212745244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843413) (lf 8486484176279750525014) (lf 1843413) (lf 1843413)) (node (lf 17249018049) (lf 7305703369191469744150) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 8781559996377811468324) (lf 2483101701)) (node (lf 15369281669) (lf 1117009265149542484) (lf 15369281669) (lf 15369281669)) (node (lf 11953868503918561476612) (lf 9371765743541136310324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806339) (lf 134703462809670) (lf 6778806339) (lf 6778806339))) (node (node (lf 385041) (lf 3539297) (lf 909823888732012592) (lf 385041)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 9371864823832450269238) (lf 5167996941) (lf 5167996941)) (node (lf 827437) (lf 7231790286609372577804) (lf 827437) (lf 827437))) (node (node (lf 46732801122309) (lf 14630871130) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 139653278580836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430150867) (lf 9150539929242110165056) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 1071933684510949388) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282651824268) (lf 1035926879402246196) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058205) (lf 8486511165991677591580) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 9371972933313251541088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 8191264178321450680342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7453376409769309945894) (lf 13221798021)) (node (lf 15503581351) (lf 1117012563684425818) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 7822338320538517733428) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806341) (lf 7674521149379438624776) (lf 6778806341) (lf 6778806341))) (node (node (lf 1433739) (lf 3391859) (lf 936859785516154954) (lf 1433739)) (node (lf 4228243495) (lf 14227767354) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 9371981917422762115126) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718383) (lf 6051225687487578062860) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 17046790270) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 810733698726395932) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804051) (lf 7896161338824648720460) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 7453250299084138692628) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966579351) (lf 1035927978913873974) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 7822239236948668891180) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 1103492968507588616) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 765696606027989018) (lf 3260687) (lf 3260687)))) (node (node (node (lf 145136608681990) (lf 3342663) (lf 7231979454286396899370) (lf 145136608681990)) (node (lf 101166211170440) (lf 10469457948) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503909063) (lf 9150566944242804670516) (lf 15503909063) (lf 15503909063)) (node (lf 61029808365607) (lf 7453250292487068925960) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5435957257) (lf 3383707) (lf 909831585313407038) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 139650862661696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 1144026463994478650) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 747674510937079820) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 1116978477548142603) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8486322014807327686684) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650887) (lf 9150593979034708475980) (lf 16577650887) (lf 16577650887)) (node (lf 141304358756543) (lf 7453178242589612261398) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3422871587) (lf 139647037456442) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 8486367059599694495788) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424395685918) (lf 1103490771363348516) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 8781541976481743814682) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 8781587012478017601562) (lf 155653)) (node (lf 12013838499) (lf 954868683447631936) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 8043699245025388494892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862871) (lf 1103492970520854566) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 221195) (lf 3178833) (lf 7453367404769078444074) (lf 221195)) (node (lf 32438613270563) (lf 123155772080156) (lf 32438613270563) (lf 32438613270563)) (node (lf 13356277897) (lf 9371972909123995729972) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 7453277314084833198088) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 1105931) (lf 8191264204709729747014) (lf 11879456909)) (node (lf 12953460911) (lf 125358016593996) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 1008923970718318650) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 819749699509993516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 963856087936090140) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 9371981929517390020684) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061708850118878) (lf 7305649325995941199894) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335431) (lf 3260715) (lf 7674701308757696561188) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1117004866834595916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 9371954890327439704108) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 134705074077790) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3490139) (lf 7305766433879904206896) (lf 95118293049477)) (node (lf 3020251149) (lf 136350985551916) (lf 3020251149) (lf 3020251149)) (node (lf 13893214411) (lf 8412580088802280210486) (lf 13893214411) (lf 13893214411)) (node (lf 197920146923620) (lf 909801898499457032) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 123159932829786) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 8043699256020504772672) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 8191210129628363997196) (lf 8523817079) (lf 8523817079))) (node (node (lf 86322065875085) (lf 819754097288069172) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998273120780468) (lf 8265096193911231774748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1794139) (lf 9371981935014948159574) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 7453277330577507614758) (lf 2483200005)) (node (lf 1368103) (lf 1008923970718318603) (lf 1368103) (lf 1368103)) (node (lf 14295802051) (lf 1026919677798334516) (lf 14295802051) (lf 14295802051)) (node (lf 1876195) (lf 134706147213416) (lf 1876195) (lf 1876195))) (node (node (lf 647175) (lf 3228009) (lf 936853188446388286) (lf 647175)) (node (lf 846773498580123788) (lf 112162400469046) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082885) (lf 8412679167994082541622) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740300070990) (lf 666609717644263436) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 8265123235300205346880) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 6125012668180596998164) (lf 17114783927) (lf 17114783927))) (node (node (lf 778271) (lf 100059450884107) (lf 778271) (lf 778271)) (node (lf 35738356244527) (lf 810742494819418156) (lf 35738356244527) (lf 35738356244527)) (node (lf 990912328639266970) (lf 9372063007504822370404) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 6272631660065350516762) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3522881) (lf 8191264187117543702566) (lf 319495)) (node (lf 11208532105) (lf 1144037459110920203) (lf 11208532105) (lf 11208532105)) (node (lf 56630687883331) (lf 9150503893848021368884) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 6493992579054663139336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433759) (lf 3375481) (lf 114361558171728) (lf 1433759)) (node (lf 12819243183) (lf 15435874362) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 981890277923356730) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 7305604284502109274124) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044239291965446) (lf 85765799510027) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 8264952078723155656732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 7453340371076686266388) (lf 2007261) (lf 2007261))) (node (node (lf 6510092317) (lf 112155286781963) (lf 6510092317) (lf 6510092317)) (node (lf 140200551833775) (lf 864785690750566444) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001999) (lf 1103490769752735756) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 855785094605422618) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3326241) (lf 7010528450110397169700) (lf 286731)) (node (lf 15235080355) (lf 1008911876090232843) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620096901296) (lf 8265096202707324796972) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140202699612375) (lf 1103492970789290026) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1269899) (lf 3342673) (lf 8781541985277836836906) (lf 1269899)) (node (lf 10994520700901422022666) (lf 139648446742556) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1712325) (lf 918834384642457654) (lf 1712325) (lf 1712325)) (node (lf 135805726941351) (lf 891813890416492552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 11543830572) (lf 8781650087062056714310) (lf 14027202705)) (node (lf 12953460909) (lf 119860995244116) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292496) (lf 1117012562409111610) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 8781415867995595816972) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 918828891312324652) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 8486511196778003169364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148553160883421374) (lf 7453232285785140805654) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7453376408669798318116) (lf 1335443)) (node (lf 125905692565667) (lf 1144026463994478603) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 9372062976718496792620) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 1103492972131467326) (lf 15101321425) (lf 15101321425))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 7453367408067613327408) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 105565196386356) (lf 3020201997) (lf 3020201997)) (node (lf 14698537163) (lf 7822338321638029361206) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 5682263784414951669772) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 13691347020) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 9150503900445091135552) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 8191246158425383026700) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914386137229) (lf 864790088797028363) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629402) (lf 8043744272225569259548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 9371954915616207143002) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 909828290939273254) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1144031961552699403) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369609413) (lf 7822284277342989189172) (lf 15369609413) (lf 15369609413)) (node (lf 15504007363) (lf 828739306377019400) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 909834889216999492) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 8412697182392592056374) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538181550126) (lf 6272568601973985820684) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136283269) (lf 15435874315) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 7822194192156302082076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 8486511185782886891584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957162926262) (lf 7010456383720266088468) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 4228112407) (lf 954863185621057590) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 8043591158634331406380) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1103472077786349576) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8191102050933888303130) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3227973) (lf 7305703380186586021930) (lf 1368199)) (node (lf 12416589989) (lf 1117018061242564708) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504384708614) (lf 8043744285419708792884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099004218327990436) (lf 7674584199774221926408) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187857) (lf 3473785) (lf 882809987549134910) (lf 1187857)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1116998268757737530) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 8781343810401557757964) (lf 16040730801) (lf 16040730801))) (node (node (lf 118209782145171) (lf 963856091493089308) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 819740897981153308) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 9150548943038434689100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207314882576) (lf 119852807700491) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1144019871287656606) (lf 981879282807029804) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 52232909938767) (lf 134702523662358) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 999900282681540634) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 7674638258362913259556) (lf 548899)) (node (lf 1351717) (lf 954875276826345483) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 8043744281021662281772) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 1103490772168654896) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 42334217805837) (lf 3490133) (lf 8781559999676346351658) (lf 42334217805837)) (node (lf 11745452195) (lf 105564659515436) (lf 11745452195) (lf 11745452195)) (node (lf 114362498449544) (lf 1026920777309962294) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720846502) (lf 7305766411889671651336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812111379) (lf 12080021515) (lf 8781587038866296668234) (lf 1812111379)) (node (lf 12953460881) (lf 136353669906516) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 1035953265466703930) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763))) (node (node (lf 981870491076804746) (lf 1008900880973791243) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416639157) (lf 8265006121918684200988) (lf 12416639157) (lf 12416639157)) (node (lf 1843415) (lf 9371981933915436531796) (lf 1843415) (lf 1843415)) (node (lf 17249067201) (lf 7305676347593705472022) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7674755351953225105444) (lf 1089541)) (node (lf 15369347237) (lf 1008922874092453972) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021443) (lf 8264961099116549947444) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564942032) (lf 1103503967650562116) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 8781541988576371720240) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 119858847760436) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 8412634131997808754742) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168258218) (lf 6493920523659648335884) (lf 15168258218) (lf 15168258218))) (node (node (lf 46732801122323) (lf 14362435670) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151171) (lf 8265096213702441074752) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 909804097522712588) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282651873428) (lf 963869282075574283) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 8412697168098940895260) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 9150621008329054142554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 8191246163922941165590) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3244351) (lf 1071957877524906022) (lf 13221601413)) (node (lf 12282290339) (lf 1026940568519524359) (lf 12282290339) (lf 12282290339)) (node (lf 15369543813) (lf 8412580087702768582708) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 6493929528659879837704) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3342703) (lf 999907981276201030) (lf 1433745)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 8486511180285328752694) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958063) (lf 7453160222693544607756) (lf 1958063) (lf 1958063))) (node (node (lf 954862087049461892) (lf 16644137080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 8486276978811053899804) (lf 1499191) (lf 1499191)) (node (lf 186922681647124) (lf 9150620994035402981440) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214))) (node (node (lf 12819095707) (lf 1008906378532012039) (lf 12819095707) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 819749694074175532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 1103486371437723656) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7453250302382673575962) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188959098322862084) (lf 3227975) (lf 909828291207708714) (lf 1188959098322862084)) (node (lf 828759099600830600) (lf 94568469331996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503777987) (lf 8265123228703135580212) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 8191102041038283653128) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 3219847) (lf 8781541996272953114686) (lf 5435957261)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 981896874993221690) (lf 14027448519) (lf 14027448519)) (node (lf 15973613744) (lf 7305658327697637818380) (lf 15973613744) (lf 15973613744))) (node (node (lf 963870385950048390) (lf 1008892084880637959) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 8043600157037493141532) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038151) (lf 9150566957436944203852) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563509310) (lf 8781587009179482718228) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2885984291) (lf 125353654517818) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 134700510019610) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 7453367395972985421850) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 936849888569327652) (lf 1204357)) (node (lf 55528894341157) (lf 1008918473160097799) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 134702926594110) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 81000834017453136398098442) (lf 3490135) (lf 936849889374634032) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7453376393276635529224) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 12214951990) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (node (lf 1712333) (lf 1144040757645852730) (lf 1712333) (lf 1712333)) (node (lf 2007269) (lf 101164465848332) (lf 2007269) (lf 2007269))) (node (node (lf 1946378253) (lf 1116987273641295883) (lf 1946378253) (lf 1946378253)) (node (lf 16711622839) (lf 8412634117704157593628) (lf 16711622839) (lf 16711622839)) (node (lf 16711950549) (lf 9371927891819419615318) (lf 16711950549) (lf 16711950549)) (node (lf 2105569) (lf 7453277321781414592534) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 8191291207615796346916) (lf 4630585349)) (node (lf 125906229502117) (lf 1144030862041055243) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 864790088797077556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806307) (lf 1103496271471706186) (lf 6778806307) (lf 6778806307))) (node (node (lf 647185) (lf 3424615) (lf 8781560002974881234992) (lf 647185)) (node (lf 103915728511117) (lf 136351522422836) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 8486457137089800208438) (lf 5436448837) (lf 5436448837)) (node (lf 630829) (lf 7305577262904345001996) (lf 630829) (lf 630829))) (node (node (lf 10182836931262867980292) (lf 15033491552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 136354877866086) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698586323) (lf 9371900858127027437632) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 5682272796012252938260) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 1116991671687872523) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9371954881531346681884) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 9150621011627589025888) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 909809595080851478) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7674737338654227218470) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 1144034160575987723) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 7896125296833490157620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806309) (lf 8191029983444245594120) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695883) (lf 3424627) (lf 999910180299456586) (lf 1695883)) (node (lf 7449468967) (lf 14362001466) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9372062982216054931510) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 6125012663782550487052) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 774704900767711243) (lf 47832446984211) (lf 47832446984211)) (node (lf 65425170161703) (lf 7084360458003596869660) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916693) (lf 8043735291414593568844) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 7453277320681902964756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966841503) (lf 1116992771199516683) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8043600165833586163756) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1103503963624030216) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8781415875692177211418) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122437) (lf 3162443) (lf 7305766430581369323562) (lf 1122437)) (node (lf 101166882275464) (lf 105563585773596) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023109831) (lf 9371927873127721943092) (lf 127008023109831) (lf 127008023109831)) (node (lf 56631493189671) (lf 7674611221371986198536) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 401425) (lf 3408255) (lf 8781560010671462629438) (lf 401425)) (node (lf 1369121227842879504) (lf 116561923440716) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972619) (lf 981901273039798330) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 8781397853597086302220) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 1116978478823964700) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 9371765730346996776988) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430036119) (lf 9371954907919625748556) (lf 14430036119) (lf 14430036119)) (node (lf 140204310388959) (lf 7674539171474529533974) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6644097059) (lf 139646432919563) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 9150449846254446313516) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658223678075989245982) (lf 1103492970386636836) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375389) (lf 7674755346455666966554) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 828753601907441700) (lf 286725)) (node (lf 15235063971) (lf 963875879145439243) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862863) (lf 134701315325990) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 352267) (lf 3211601) (lf 7453376411968333201450) (lf 352267)) (node (lf 90067113590792198824411146) (lf 125354795368476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712327) (lf 9371981916323250487348) (lf 1712327) (lf 1712327)) (node (lf 131407143526567) (lf 7674638242969750470664) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 10470088732) (lf 8781560015069509140550) (lf 14026940557)) (node (lf 12953460909) (lf 126457528238156) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 1144031961552699450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 7453250294686092181516) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 94561892663307) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 981870486714007580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 9372062994310682837068) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708850118846) (lf 7453223278585886048278) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1204363) (lf 3309867) (lf 855774096133701668) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1117004865827602443) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 9150611975841031946284) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 16443179112) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479093893) (lf 3539291) (lf 7453340386469849055280) (lf 112710479093893)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 8486367065097252634678) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 8781559980984648679432) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (node (lf 1712273) (lf 8265060184905422045248) (lf 1712273) (lf 1712273)) (node (lf 8121147495) (lf 855760901994168332) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186389) (lf 819754091852234763) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576050203) (lf 8412670146501176623132) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 9372062999808240975958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 936849887629803542) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 855785095410728998) (lf 4630683653)) (node (lf 56628540137507) (lf 1008923973604081750) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543875) (lf 1035926877187293236) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 3309929) (lf 999903583229689918) (lf 385055)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301387) (lf 8486466144289054965814) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648378493358686254) (lf 8781316788803793485836) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 99516339626117) (lf 15301640203) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 774704901707366428) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 8412697187890150195264) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 6272586620770541846548) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 864791188308672523) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 7084360466799689891884) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 9372063008604333998182) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3547567) (lf 8781559997477323096102) (lf 581639)) (node (lf 12416589991) (lf 1144037459983581280) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 9371864822732938641460) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 828752500516749320) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695903) (lf 3408249) (lf 1071971072872398928) (lf 1695903)) (node (lf 16040468655) (lf 16643981370) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 1008911876090232890) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 7453178237092054122508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546408279781031942) (lf 918820095219302428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 8412526031313100505116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470487) (lf 9371900864724097204300) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 7453376399873705295892) (lf 2007229) (lf 2007229))) (node (node (lf 6510092305) (lf 116553870163979) (lf 6510092305) (lf 6510092305)) (node (lf 140200551833759) (lf 918828887084318764) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 134702523645972) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 882806692369694746) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 7453250307880231714852) (lf 548875)) (node (lf 12013887651) (lf 1008911878976176192) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 134702523875376) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1400971) (lf 3375445) (lf 7674755355251759988778) (lf 1400971)) (node (lf 10994520702000933650442) (lf 98967589650476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027366537) (lf 954863182198292534) (lf 14027366537) (lf 14027366537)) (node (lf 131407143297191) (lf 909828288926007304) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 936845489248239752) (lf 11543863340) (lf 1071965570348154950) (lf 936845489248239752)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010252525584) (lf 1026943867054456890) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 711654513434574986) (lf 954857684640038919) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255893) (lf 9150593983432754987092) (lf 15101255893) (lf 15101255893)) (node (lf 17249067257) (lf 7674593214670058078230) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7674737337554715590692) (lf 1597587)) (node (lf 125906229436579) (lf 963886874261880843) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 819754092120686644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821471) (lf 1103503967247908926) (lf 17248821471) (lf 17248821471))) (node (node (lf 7526974222789667537028) (lf 3342687) (lf 7674728336952530599984) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 7896125297933001785398) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 6051198665889813790732) (lf 15973761226) (lf 15973761226))) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 9371864829330008408128) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 891789699013197836) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506572181645) (lf 918833285130780683) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814563866) (lf 8265105201110486532124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 8486529214475047567450) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293443) (lf 7674728322658879438870) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 936849888703545382) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1144031962425442390) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758931077) (lf 7896071253637961613364) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 3260783) (lf 936856486981271620) (lf 1187979)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 8486484158687564480566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 828744804203675660) (lf 1958119) (lf 1958119))) (node (node (lf 810733704834072708) (lf 15436177510) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 8043555121041219354652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7453178241490100633620) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 963870384875814966) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 8264952087519248678956) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 1103475376321282056) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 828755800259641370) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3342661) (lf 7453277332776530870314) (lf 1630343)) (node (lf 11879620745) (lf 1144039658134208523) (lf 11879620745) (lf 11879620745)) (node (lf 12027736550504854511622) (lf 8265105214304626065460) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155788124324) (lf 8191093033839028895752) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1140957193) (lf 3506553) (lf 7453376422963449479230) (lf 1140957193)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1144019866924613690) (lf 7449731143) (lf 7449731143)) (node (lf 17248690353) (lf 7453223273088327909388) (lf 17248690353) (lf 17248690353))) (node (node (lf 118209782210711) (lf 981870486713761799) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 7084369465202851627036) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672278) (lf 9371909871923351961676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 8191264177221939052564) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089473536049168) (lf 123151745236999) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1144019871287591070) (lf 1144008871808286764) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451415) (lf 1103492969447112726) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 101165405372442) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 882806693040783396) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 954875280517398604) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 8412679162496524402732) (lf 6644359235) (lf 6644359235)) (node (lf 140202699579551) (lf 1103492971191943216) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 80999653353768227677749252) (lf 3539285) (lf 8191291210914331230250) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 112161729380396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 7453340364479616499720) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570207763) (lf 12080734260) (lf 1071978764487688286) (lf 5570207763)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1117018059967332410) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 981871590588432522) (lf 1026915279751708683) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136901614297269) (lf 9371810766343270563868) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950551) (lf 8265123247394833252438) (lf 16711950551) (lf 16711950551)) (node (lf 2105593) (lf 7453250300183650320406) (lf 2105593) (lf 2105593)))) (node (node (node (lf 872488965) (lf 3391797) (lf 8191264186018032074788) (lf 872488965)) (node (lf 12148056197) (lf 1026937269984591883) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8412535051706494795828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1103492972668338246) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 3490145) (lf 7674755358550294872112) (lf 139275)) (node (lf 103915460059277) (lf 123157382692916) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 8486421108292781178934) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857051963562) (lf 828743704692031500) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 29139004465157) (lf 14630838362) (lf 29139004465157) (lf 29139004465157)) (node (lf 169328347856932) (lf 126459138850916) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151123) (lf 8412670166292385923136) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651873420) (lf 981883680853491723) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 9371927859933582409756) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 9371981937213971415130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 8781541974282720559126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3277119) (lf 7453340380972290916390) (lf 11074183301)) (node (lf 15503515811) (lf 1026940568519524363) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 8486367063997741006900) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264581) (lf 828744803935240200) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 3482023) (lf 108864000032838) (lf 1695889)) (node (lf 4228243499) (lf 12885426234) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 9371954895824997842998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718439) (lf 7674521151578461880332) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957683957892) (lf 17046757502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 9371720694350722990108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531270608053633044) (lf 9371981922920320254016) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924200) (lf 7453232284685629177876) (lf 25233924200) (lf 25233924200))) (node (node (lf 14966579355) (lf 1026920777309929483) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608856825886) (lf 7084369473998944649260) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1103489669972656136) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188959098322862084) (lf 3260743) (lf 936849888971980842) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 98966515908636) (lf 101166882275492) (lf 101166882275492)) (node (lf 14430101703) (lf 8412697181293080428596) (lf 14430101703) (lf 14430101703)) (node (lf 57731273252903) (lf 828755799051681800) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139273) (lf 3416479) (lf 7674755366246876266558) (lf 139273)) (node (lf 35737416622125) (lf 126456722931776) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 1008918473160097850) (lf 14966989007) (lf 14966989007)) (node (lf 140753461969072) (lf 7453232280287582666764) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 963870386419851398) (lf 1026906483658555403) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669479) (lf 8264961085922410414108) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716439) (lf 8412724216084984234060) (lf 16577716439) (lf 16577716439)) (node (lf 1720444884026638398) (lf 6125012669280108625942) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6644080675) (lf 126452897726522) (lf 6644080675) (lf 6644080675)) (node (lf 4362592305) (lf 8043645201829859950636) (lf 4362592305) (lf 4362592305)) (node (lf 105784551419033653416149022) (lf 134702523777060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7453376403172240179226) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 101166076461092) (lf 1335429)) (node (lf 55528357404677) (lf 1008918473160097803) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624713411) (lf 8486484153190006341676) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 134703329247300) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293082253) (lf 3359067) (lf 999900284157935664) (lf 95118293082253)) (node (lf 3288703019) (lf 123156845821996) (lf 3288703019) (lf 3288703019)) (node (lf 12175202411205714526218) (lf 7896071254737473241142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755045) (lf 8191246156226359771144) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 1105978) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (node (lf 15101206733) (lf 1144050653250650170) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253))) (node (node (lf 15944730714125) (lf 1116987274916986924) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 8486421093999130017820) (lf 12953526453) (lf 12953526453)) (node (lf 2040021) (lf 8412724221582542372950) (lf 2040021) (lf 2040021)) (node (lf 2105537) (lf 7674638250666331865110) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 828755801064947750) (lf 1409392645)) (node (lf 125905692565637) (lf 981902375571374166) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910645915652) (lf 918833285130829876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913024067) (lf 1103503968053215306) (lf 6913024067) (lf 6913024067))) (node (node (lf 253963) (lf 3457383) (lf 8191291214212866113584) (lf 253963)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 9371900852629469298742) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 15033171979) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916265447603) (lf 139653412798566) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916739) (lf 8043744292016778559552) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 828744804740546580) (lf 16712130743) (lf 16712130743))) (node (node (lf 253979) (lf 1144013270459334708) (lf 253979) (lf 253979)) (node (lf 864795044384964764) (lf 8486529180390187106332) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 999920078253867210) (lf 9371981940512506298464) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 8781559988681230073878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3408193) (lf 8191246172719034187814) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1144034161448697946) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 828747002958528520) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302663) (lf 3473779) (lf 111063023288394) (lf 1302663)) (node (lf 7449600047) (lf 14630469690) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 918839882200645690) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 6272586616372495335436) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447049751) (lf 774704907143184412) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161687) (lf 7527082315773431414812) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832803989) (lf 8265096220299510841420) (lf 14832803989) (lf 14832803989)) (node (lf 2105589) (lf 855785094202769428) (lf 2105589) (lf 2105589))) (node (node (lf 999903581552459926) (lf 1144014369970962486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117047) (lf 8264961094718503436332) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034775) (lf 134699302060040) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 7305703371390492999706) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187977) (lf 3195211) (lf 7453340383171314171946) (lf 1187977)) (node (lf 101166882259080) (lf 112160655638556) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486466157489704943750) (lf 8412724202890844700724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 765686710423339016) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 663569) (lf 3441023) (lf 936853183077679166) (lf 663569)) (node (lf 1369129474381430800) (lf 117661435084876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714443) (lf 1008922871206674490) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 6494019602851450667020) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1144000076588236828) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 864776894657544220) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 9150611993433217990732) (lf 16577650839) (lf 16577650839)) (node (lf 140204310388927) (lf 6493992586751244533782) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422904355) (lf 918839882200645639) (lf 3422904355) (lf 3422904355)) (node (lf 106115691389105) (lf 9371810775139363586092) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 134701181108260) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391773) (lf 8191264180520473935898) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p37182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236e47b88db0e05451602b9144a577018495d52c3874e0f52960d23b105d4afe07b92bd80c201ea95dc03b00e54ae607b82cf10354ade03091c4a56b018401e8074a56703e4958c3f705fd475e31385109037018490288ad1036092c008800723ad481603087c50fde48128fcd1f904a14abe0cc81ea90af234442b52ad8232071c04383a706b6060494792aba3fa1fda8efc017019a477c3d352a9915a209a953c1d907114a9603581db0af205ca950c1c9010a4a82436c8e310d94a8e08e924c90f7216c43d52a187aa060442c88ad0ff547d68fa80cca53f1f5c06651e1874e03348f08180a27744ec286529d819a144489dd13b0fa94a6e17386f08fc700e403080f7033601d43f1813ca53348f40f4529786de102294ac17d164d4a4e03080ef012e01d4948d23b0f994a3e08c8160a51b14cc2ef85aca517177c6dd528983aa4a1e17283ee850f021c1435285878e0fe2941c0cd0bc207b2940c8fd109723dc425527fa3fa201a93ec8d1104949ee0ea82ef07dd49e6446885b0fa549de41388ad0fa149d604581050576487a3dbc7b7112949ce3928752a4e323f4450c8f7114123a647588e8a4df1f74066489d913a22e4480489191ee2242936c31b0671454e40f915305f5486e90d91c8a31f0eb4424c3f9231e2122935d1ab066d49a628f86f6a4cf1cbc2f38774a4cb0c6c19b526383aa0fca930c3110811497e41e886711e2448a92ec33724b720f443388f10ea9496618f83d1075923e647d88f923491f8e3f188f50f7d495e18d83ad109223ec4728752a4ab30842f78c18a4a713e407552518a0a187a927c1031025470e06980d92385493603581d906e205c291bc31b246d492e03287db103203343608252a4930a24923c0cd23be2082922c8f3103d490e0ee80eaa48307e433f8252a47f238c40b523d900e48ee47187c0a44b0194912523980c603348fd81668f4b1f543d2882b05fd48de19b9183075948d647d8848a4670e641f95231919a1b1a917c29f051148b619b9227a3561d4a3e5d2270f9548ae14d828924532084913d20105f9489601c8072a35b46b43a9522381fa481a910c8f50f95487e02980aca43b021c03281f92416486e1449219902a485e47a8820a3f347e440b521580ca482a909c1bf033a033404c91f58faa23cc3e448138116012c05647b390f603343d987de8f63204c40d87a50f621ef443c91f4a4231f6406647ad819a1f543ec87a50f5a1ef443a91f5a3ea01da907c8e310e9483641982fca41707e41265209882a15ac2385207819a1f543d2882b05f94816039800502c1480e04b82fb0f96480647a882ca3ff024427980eaa3ef47dc06651fd91c61faa8fdc7eb23f3238c3ec51f78fb6452c0b048338f6220ca8fac00908d547ce47987e68f53018c3d451f180c600ec07b91c580e603348e287bca3df0fd417f51ed91a21fe28f5c35507d5474e8e98812a3d3071c0b051e791e6204a8f2c8f50fe921c64798870a3c703348f0c7f523bf23d43eb51dd900607aa8edc1e9019a47144014193811a064a3d4c119019a1f543eb87d90f4a1ea43d688030fea1fac0f581830bbe058a8ecc11d02e11fb63f688d11031475e0b0807323ab1f9c8e9c8f30f79474647a87e2a39f0c4420651cd8f62206a8e5c81b019a1ec43ee4197811a065a8e4c1f90495065e0928196a38f0bec066882b238b23cc3ea51c380a202b28e0c56102a946fe8948750a25b02340cb43ed8e4a44b21f5c3ed01ca0faa423c7910dae1e1a3dcc7b9108d460e8c18848a37b082c1068718a37715548dcc8950eaa1ede3db88eea36f1c948d287bb8f7623e28dac31123671e7c37c51b1875a1c042d651af8142136a8d2c7250ee91ed63a8916511d21ed443091a4a2ef45dc42451ad867246ae473883791ee20da8d4c8e70ea94676390919ca34f23a43da886107f11eee3dd88e50ea9469628486f723470bd41fc51a18f4a2214287519f8a5a15528cec3270699466e0ee83ef01d218828ccc1310671465e38d87970eb946563808338a3271c943aa5191840e00ca8c7c7bb10b9224e4498554a31b14bc2d6518b8e621dd28c4c85d107f23ec41f51878a6616b28c2c8f9230723ec41a518186320ce28bfc5cd0ed5237646e8702a2fb148437b489391d6224a8bdc7390f0d45e645288b9109d227e47d889ea2ef23ec47251758f6a210c1b251738b5a45c638188a311d6237244cc8fb113120e64758838a2df0c5418280eaa2db0edc3b5516b85d60a5a8b4c5d708ae134a8b3c5cd0952134a8b2c75122c718a447488eb116919a638e8668a2c31e3c3ae515f8e620f341b1515d8a5a154a8adc5870b0204ba8acc3450242053a89cc4252271455e17e91559026454e479882aa2a314040ed85870c35453e1da876aa29b21dc8a5c8d10fd9452606e80e30065081e10282070e31451e39c873d0c3145161a3814ea2871414075514182461532454c8f3115144fe08e8150a27b174c26d513b91e6221289cc09109f612c230ec091083e44e230cc61d01ce186289cc4c509e612c2117c241045e00ca89bc5db077a1daa89ac5db0ed544ce1048296a263174c3b5512f8d1e4472292c52501d544b63a9912b8ee644a6472912791f623e2892c7290ea9448e3958754a24314fc2a08032a23f0c7c1e183aaa23b0824174825ea237177c88cc5330b55) (ReplayFast.packedGroup 6 0x122485b80ff019a138c85c81db0b0e05da0d9c07b05a248ac9418fd503920fdc126931d20e906c60d9876903614c767838fd5010a0194035934b023a05c40ed82712122403c409931ca6973c1c7ad803f1faa067407e808524060a9c9a4c271201d09361fb8fd503920b4483a80fd1faa0214032806b04e2403c84981f3049a04740b881db2122204c8e586770916421a409c4e309da423c2449086849b012c138900f03e6424c081808b01fa3f540428f5b022a01141268299102602c42ed81b50ec64c5624986f8849b019417d91c7105e238c3d58811102e005c112824d08c61994843848521094a0e168808703f24a0c98a8ee7053a4c8298ac1f905a24c5478c933f81e60a740ce9336a67b044408e928f267706740cd8ebea62b07e498a829d05364ce61388eeea62b0b4404383a7262a0a3a99bc087074e0a3c41388ad0fa24a3c0028096a5074a0c997cfe903f2021c16882711f8e0a6c990d31505114a0e0fc808700ca0b440e483a7051e208441388f5115a1f5c40287fb26424a3c0c2811125060b4403580fd07ee07b40b880cd03b6178486e5283904223d440287d7010e0194168806b262a05c414d827103b640dc07e83f725054c86081819910260a6498ac82111ea20b4983c0fd25cb0b4417e52cb853a0a6c777528f810e07241d39337030148ae8208fcb23930fdc07e83a705a24724826521b8c4e4192900c0871012201446888f5104a1fd497251c9810e09c480481f50536454c14747eba402208203dc07b0fd6415c3fcd0a720fe1fe47f84fbd853609c481147f9810a0b3c86182710ff2408c87d8101053643dc90e84890cee43ba3fcc1f9059e09c491590228fd71fe47f0904520de3e7404283a705b607e4147882311c61fac90247f985a21fe47de91c91f2e3c1c1ad921b201e09c483a521b81e601940f982a722ae092a8e4c2d1010e07e48e48f7b1daa0e9c147882111ea20b414e80f305f947261ad81f9010e019416891c91dce0a7490d51c986b607e4043806505a20e9c99e4fbd85a241047e58f8d1dee021c0e483a702320a741458827115a1fec0ce81808ff30b443fc80651f7a3f5404281c901fa41d413884930916424c807908f210e07cc27093209f7b0b447de8f7b06b607e404380652392205c471882305120a6c7e382711fd13ef60fc808700ca0b441d3828f1046208447188f5102e20b49478101260e07e403282d11f723ef4244824d0cee3ec2947c06505a24724997835b04e23e1c1fb92caa40b0724032835b251d1fe67e587f90202124c83147f99f1a04640e49041074e021c1689205033206043fc88d1104a0a3c0fa900904e24132902c10305a2204c90f8299245101ee9029057214e3fc483f8e9701f207e4167806500f648be042881f8f7a23cc40f922ea59300c4017824322d2055a89dd31509c6189c89d5205a67641148208e731f963e341688087074e018407c81c9023248140c385a507ee4b2483293391046208447188f50fd6201442992d303de0f5c2b286250eda186299cc0f900c2021c168828f000e01cc97ec7c111c620bc95852c98232021c97e92c8a43f021c045828f051607d414c921f20114bf6411882111c623d43f587d72672058a902c0f900c20e9c04382d10fee1fe447188d10f82209497e47e7839203e403083a705a24a3c3f388f30f7a01840439205115a209c97ed2fd051d4cee16d933b06b63dec7ce8e591f2e021407c83a703f20a3c41088f5105a4ac299dd33b1cc23f847bd81cd25714cee16d8065010a4cfc0e4933b20dd4d1e38686b4a68b0e9c07c8037053a0a2c41388ad0fa2067404b5343881e118c2b2867109ba4d06858847f80de11fa99fc3a703f24cf6147882311c6205c8e4533b9f2e4ae473d53398bda033299bd27d051d4cd630f86212667150c2e253318da24b0e3c8878aa4fb49f43fc4859915a2162205c2db00ca072496191c9102e238c42a440388161d8c201532fa09a4cb61ad8fa4a6570c441f553298bce3052441c85b11054c9e28e84d28fe723cc3f9532582260582991c02f08b94c8633b91caa48f491c147531f8536481a98ec2a701e6471a98dc06504994c6627b86f6a62f0fdc8e353158202138c06647db8fb60332989c19903014ab603292aca623043427a80eaa61f0434986c4f701d547d68fa809a96ff2db41e68b7e8fcb23443f252f380de4bca985c3f703d14c2624386f8a60f0d6c8e45305810e48e2981c31325e1468643887bc8fab03348d087d4a6030c0c075527fa4fe07ba97fc41509414bf60038072a3f347e406652fb85aa472297cc10d25e94bde439887f91ea21fa97ac08f05c203aa979c57d02e54bbe0308077819a1f5447987bd00ee001c8e5430f861e03aa8fdc4b30a1d21d606691fb02c51f6606687d50fb223cc47187bd10ea4bbc23452f180da0b8c07552e98392021497452ef801201da976c6250a214bae1ad881aa5d30464973c35b24714b96147801103014b8e1aa83f28fbb03343ee88ad11a61b2a970d23b10454b7e07c84e70f594b7626f8061082a11aa96dc06108d54b6607c84ed0cee1eb296bc52101d51f7e3ef80cca5ab189c2fc52d380c2058a968c3c303d14b3e313929ca59b48ec44447ad80c21eb2965c29b05f54b2614f828aa58f1f5406647a5819a0fdc3d252c585320bf28e5d1cb0499)) (q (ReplayFast.packedGroup 6 0xdb41a381550aba1c6410384290065214e90b8852904307e404382cf00ca0d5488e88151032473490b880910ae0a3c14483a705320a6c7308fc701f248ac1fb88d503863d3c1ec8f7b24de0474410819903da17a49528ffe9043047402991c31042053c0b9834723931d2c1c44827851601ec1aa8817051601ec1aa882720fe41d407e82cf04e2403c0f9824b23ce20ac9594827904e4cbc7f8482783f20b3c88e8815242e0a3c14483a7104d205e8538fe120de0b5c1d381f90fcf0a3c1c7c823247e092a1c3c3870e220e3a145cfcb20ae410482283a705ae1f9c77b829d01e648a414547e79f96415c0e4904105ae0e9c822807b06aa022c8e48e7301f21f9c7c6806b07ee0f5440b88531eae485c028811d051e0a2c0f8801103ea0a6401992a12012066490f80b5020e48241a3904ca42748ec03a51c99f96415c82091c9208944ee080913a902f06fc40b47a983961ea23ebc2cd0fad482e16b9336a413008496452038106480a8fac08323e9472e03291caa3f301948fc51f18e56495a8f4c2dd2495475e0789212a2d70404287516181124b7a8acc2cf25b11ec603387b0a2a707048f848fb85ae4a3a47bc0fb0a1923d627191d691e7022497f48eb85b64ba2471c0672481238627492088fc704543f148df81064a4a46ec1c126492366037931091af070496948d583824ae2469c4e125b5234616a921c80f3018403c407580c201d20c0c0850301092e032824a8137020c04d428d810e0a32144c0870511060e0428182830f02140c3446d80ce11b2235c06708d5025e0418096893f022424f446980ce11a2238c06708e111be033846e830b02140c2424f80ca093a129c06504a50946032825082cf018c0b3416380c6058a0b2c06302c905860318160893b022424e40998106026204ec08301390a3e043828e89430224250428b810e0a2a465c8eb11b922f647588bc913723ac44d484391d6210a3ffc8f70ffd1eae47187aa918b238c462481191c6204245cc8f3258d1e8e47987a290fb23cc465486791e621f2432c86710c921464338850907b219c41e48b7917222da452c8b91149225645c8894900322e4400441b91ae106a45fc8d7117d1ebe47d87ae90b7216c46a48c990b62322457c85b115d223642d888c90df216c43748ad915a234a463c8ad118d22ae46888aa9013234440447a791ea1e9a435c8f510d5203e47a880e8e072384381486991be1c0a3d7c8d90e05106e434841a802f1ebc00b47ab8f56005a3d3c7a7002d1e8e3d1801680e703dc0308072a2670e9c0e482d707a944be03081bf01f200e40cd8072a23b019497d4fbd8232018c8f447f5837e1fd270bc08f22d520b638d91609043015c8ac44b1812212c205ac08b016902c604580b08cd71c74335434f8e420d3a1a8c72106a1207e036912e84bf01b412f4297811e0a5a3fcc08f226505c6035817082ef01ac0bb417980d605e2057c08b015d02b604580ac8167022c059417580d605d20b9c06b02e519be38e866e8cdb1c7433645638e3e158a1a6c72106990d4e390835286971c841a5475d8e361d720c8c08d0321063e046818e832b02340ca41b380da4472066c2f324a501ee03d81b320ae429c7f881bf20fe02143fc8e970f4a03347b247d7a2a60a22066c11d01fa38b4035817102ea076c87c80cd05320a6c81192fd218503360fc82cf00ca0a2441088f50fae0334276881e8f4b03f40fc8085059e1e92413cfbd2185207e2be90ee8f4b207c91241b380f606cc3d2882d1fc23a1470b904520de3c4404281c905b60e9c0fc80ef051e209c45687fb213606743fa93371eba0a6415092fd202520b6168882d1f963b9c7ea8083053a07e4990482d85a202140e49283105a39ec7068f0701f200dc1fb819d2416480c7ad8299054e403c83a92fd868e015c08e806b02e205d406c857d0ae615fc0aa82070ac2090c0198647085d01ce94c8072905b01940e4808505a201ac1d381f9267a0a3c0b881751042076c47a87d7105a4bf407c80cd01f24c4c14e82fca6273ccc276857d1e514bf6168933f1c9d4a0e04282d1208239cc9a28ef6a3b301ac8ec47a5836601ec3d28fe11d0a4114837808503920e9c03082db03f20a3c410882711ea22b43eb87fb01ee03343fa8f5d023a01ac0b8817503b642e4276857d21611fd60428115033606023d2c1b300f61e947ea90411cf602140e4806507ee482c3fa8f5aa383194401947f5823a0144168806b02ea41d43fa803b007a403c84283472381482e07c819b253248923fac0f90afa15e4843909109da47123e0c7c111c620bc17f47a5836601ec03587f500ca482c730922b1e9e04740b8817503b63ffc0e180f9010e0b443d284ed0afa3fda915c0f905a24bf4912520b83f2019404382d100d60e9c147882111ea1f5c416922b241604740b88175250603e4959c3f705a20bfa941c1db03920b4475180fd019a13b42be8e9ca4570b440fc811503364a3a905c2d1010e07e41d3828f104223d441692b31ca11fd604382d100d639cc7e580f903920e9c1fb88171eae04740b8817501a6076c832920b11ea1fd4410828f243e0044989520b80c21f5c06684ed0afa416a40bc19b240207a2126c0f9244906ce03d81b31fc2411483782db010a07e41d3828f104223d43eb882311c6205c0e4806500d6482c85d86772162) (q (ReplayFast.packedGroup 6 0x139407582f321291f5e0f982cf05fa20bc408923f263619dc8438485210a01243328224857f0afc7e58ffd03f2040413892b91f8d0afe03882be8ef7050411480328bdb03f493b42bf8fce01ec3eb82bf01aa034c06b8103020e3a8402880fd037e07e403282cd010e17b493791cd1066092c1aa91ef07d117b69518e59023206fc0fc82cd09c613842728ea31d3a3a9c3c183f306aa447440a91e5242e15d414486230c420a6c2d285c90b8a39ac0c181230aba0d1c0cc8156857f01ec3f387d71016376c02880fd037e07e403282cd010e40d481c8ea12546396408c8ddb059a4b1c7358347057e06640d681af0ed618cc9128355223a205440c91e52296060c0b385a50bda1594751877b0c310afe02881f9015a0afc14c8355102d40e66ed8051011607e403282cd010e37f481ad26f239a4aa4125828906aa0a6414d80ad1cd606b40d78347266d37f626e84e309c213947518e9d1d4e0774037928290174a8c028827125a606b40d7819904e203f40df81f900ca0b34043880b091237f493791cb25520a2414d90389bfb0b340fc903505120a6c6fe8f87205a4a3c27684ef0ed60d5481b903b08020774853503581fa0b34411923f242a4b1c81c480b81fa444c04581bf03f201944059034a22707e4166811925423e1a81ac0fd059a021c93788b9255222141448299053602c48fd9034901701a40fc82cd09ba444c144829b206a138c2729037101640ea889c06901fa06fc0fc82cd1046209491f91ed101248540c181eb0bc2122c88984e1257240b2889d11303ba4442969d2d3249d17962f285e12557058c9558182a6b706fc4118825242e47f48f68809253e060c0f581e909ba16942f0862507ea3a8c1f581dd0f06186c753856509de058c74e85871cb13dbe45686c89edb13747b684e309ca3dbc7b9880b83ba4a0a3ebc7d7020639440cd80d301aa03f40df935707d20fd440581e8a6b3138c75387831d454d5e1aa8371251e3962405c0d301aa0b344058803106647bc9a55311a6220fa29aac59907494d4e0ec857902ed1f5e0fc82cd0fae0a7c14453518d6a191432982428faf03f40df81f900ca0b340438823104a485c91f91ed10124a7c125921506aa1f5c9a88e51033604540f5818303d217841fa83eb1d461e0c75386751d494d461668823247e4854138848926a240e681c867720594d4607e92c68faf07e41668823247e092c1aa806501fa021c0df9217253e209440487d71ca23a840cd84e309ca07a47518ea722770fd49a747d783f20b34411923f04960d5490a80fd037e0194043804b0fae09c492b8299053602c481c9035096619d489d903b206e4d3e3c183eaa69b107423f534b83f2479c9a4c24b06aa0fa29a2c67108fe3ca299fc0f9053e49da99ec5650ce211fa8b4c18124fa0a3a15fc34700a645a40578159057e175c99bd2250ed54cbe1038242a64304f4990813ea64b1c8438d83a4a6434994298931d8f5e20d2989c78307dd4c461798784a5ff122488ad0df0cee4342889d1130cee19d488192db22294bf6208846aa5f71b2475352e98e861e12970c5230df14b7e14e9256a5b70bcc96cc50301d54b2e9659256a5a70b043b483b90206014405781590896124c26952c98a3a1be2963c1f925730b34950c29b071d1f5e0258103010e0fd43eb8299249e02c42ed83b703694a4e179877907dd4a3e88e87ed1f794a0e17980eaa4ef07e492bc2cd071d48768f98fbc8fcf03f403d87e71ce6487477b829d033a00dc04b92130f99487690e904ca48348ec95e522f837e066c01c8072a43b48747ab92a31f1a03f49208299053640241a39169033248bc95e524b820e133c058522f823206fc16687bd0fe60604142922ea2d301440ac814f015a02d4016810722d2090a920c0fd059a4904003838ea4830b34915c0fd00ea48a690687c4a44b10041d2878f07d5487e0fa803b05124b8403a521d81fa0b3401c80750f8a20cc14f82fca41301040fa9203812e49dc14451c9810e0a6c0fa87d68fcf03f482682cd04e21f9c80447a5859a1e92210c42308421c628acc1cb1171451603a91d51f7943e6272850ea14f0bcc3bc83f08c0b1e4c3a186050f093dee41f88349c1b0b343f3c29b0f4b07d41c7d22905110a2e408882280f701ec145838f1fc241bc85381f905ae0e9c1aa87e6871f1e94145807b071e41fc70690749c5b22dc3144e0d9e0e0fdc7ea819d1c5a403c0798e0d059e0d547bd8e7b006e235489792031f2e3d6c14c837906da047402b834702aa157410387190c8a090a7bdcf0707ee3f540ce93491c5b0b3c0798041054e480a42bd1c902e50aae3df92210556025a3e5c7cb012d209e08e9144871f0a2c0fc82cf0f4a01ec1aa838f1dce0a7440bc289104648fc88e438f83f20b3c1c7828f05120e9c14e8f228f4b0a2c03d8355102e209c145807b0f4a3f5483f8e7b010a07241fb912f1eb60d5446a8f97023a014483f80f91c1a0b3c045806520ea4a948488857049607cc8078f7b210e4564849485787ee20648e691e71012215c937882b07b2138c98385e9211e0a640f68107033202b2410d1cd0f8a01d23d2c28b059e209c032807b06aa021c0fc88211d2e3fc407c88d5037e1e9488e8fad1eca20548e6921724de0a2414d9023023a0144716808b254a43e427690ef21863dee08e806b06f2) (ReplayFast.packedGroup 6 0x23ec956828f0222208c90b923f253e3d5c139911d242a0d5488a81750912161c7c64f5784e63e92702c07b051a0b540fc808700ca38140df8f571d2e393c1d3808b051e208c90b91fd253e481426e8e5900d603ac0ed8ea320b3138c2788ea120af1bb47534f579eae41061398f189eaf06fc0cc82d503f2021c032924f05320a2490b929f1eae402613990c29eaf01a404584dd01d607e416a8199249e0a641448823247e012c05792751eae133c16a82732036437c866866500920a2a7abcf5703b63e3613990dd09c6436a7abd11d04e64cb2739c1c9038e3eb2702c07b05ce1aca2f6c199249e02b4028819b1ca10a367e590410bda39cc1468ef7033a03bc01b80750f7e488415280968ddf1bbc3b5428d80f6041404585ed1ce601847e58085208238140df80f7051a444c82b82e51f1a00d401d803d0072402482c8f5724ea0aec0d781ad01621dac26790630dd64af483387bd05b2139445c4f8d81ee06fc030808500e601d41fa87bd0f8648ec8f987f3101207ac8ee8f8d0232235c7de81830bbe0d5483291eb83ba0fa28eec06b03b203ac26e921105b2419c06682bf2436418a8abc2a3243d450e2eb876aa22722a43de8075000a001c47d48a9874e0b5c3f9924522260044147428d81ee06fc0828199033649d47ab900900a207d401d80ad015e01d414c82bd0f7a487c8f9924511520b2c06582d705b20a3482b906702fa0c1c8a181dd03b241947c68fbd23d638143b687790bf21dac31384d120c5450e702929307de1dac3b6878309a2419496a9062a2270e9c0e48180a1370ef416345ed8bda4132837c2e503ba4c3a822c1dd057d0a2e0fa828905160892809c1990612493a7f0c15102b204841a54f5d8c961ad2788c41108d121a636980ea8bdb09cc03dc07b0bda426a066c1d900d60332405c1eb0132488440245ed80f617b483a47e7a636005423547d7870a0df438c4531859e19d4363441b883621a215fc2f322850aae32286b4849b48f40f5407b80f6093415590451fc241bc7888085037e03c42988e85006e0afc7ae92a310163e72298cf11208a0b547f0819d01e20e3c1389012871f0a8490442bf833e045401b80ef03f2021416a806500ea1ef43df91e7248a1e8c8e8911d242a0a2414787350c7e0a841d493208557093403d82bf055603f47ea81f9059e3b9c14e838e855714c499f8f07006e067407e82ab00e91e9e18d83aa88cf07e403280750f7a47cc8f388b90f46235c90a84dd081e159423393448a6303f42988f071cf6067413887a70082403a3e5c4bf01311e9e1678271201e0a9c3e5453183f20b3c3eb85310f4e393c72c803f254639423d3c0fd0f4e4a8c76a829d033a48241388f868f4f03f43d347d783f20b3c03287e70fad42f679486771e691f5e08c808501fa393c14e819d0fae0a223f3c1f901fa09c496547a7a6761e9c3f3803f26711f9e07e92df1d7d1e9e14d9209008a3afa298c1f901fa0b3c2988e4f258e4ce2298c0fd033a0a7490142bf9f961f9c820424d80f60afc12690451fc241bc74287a70a6242da853c337106e217c1fc4531820e03dc0df808505aa07e4032808b0782429c03a87bd0f7e1fcc8f392451172474488e9215051e137418f873522263e741b2806b03b24a8c42080eb1eba22841798115033604fc85e87a3030614c427885aaa2270214405c1191015429e08382d503f200d401e90ad099e02c414c828910274904411480b85aa07e403280750f7a47cc8f388b90f46058c9a192148f4f03dc0df808b10163e740ec92a31eba00e407b81bf010a0b54917807507ea1ef43d380d52695202e08c8085101600f485690a705aa01948f991e71172058c90a84dd09c21594338934d2161202e16a81f900ca01d43de91f323ce22e43d18163242a1374270840f0aca19c49a047a781f60b5403280750f7a4d2c45c80e11025093615f807b0bda41047ea8e7b00ca0b3c04280f9049a3d6c9518f97038e046446a83551016423c3d3900f068e01449518f9701f20b3c03292bd0f7a1efc3e291f3117221ac4198163222607c400a8007258a041c05882430966133c32a843d2109444e2b284dd23ce019498d867108ce421c23f8481081e421401e87a28f4f01940f992bb0076454c3de87bf0f4e13748f991e7081e058c98d856508ca19c423f908690174a8c7cb8fd5038e021404590b91016139427180d501a6425484890bb8f060fca85cc8b9214f1ef495e424d81f23f5404282cf00ca0f0408a8039037e066c12687bd0f7e1f0c3f988b923a220243fa8183027a04fc0f5831b075614bc2f0884f114a16aa405c80b09c201bc843503b820e06bc26880ae8faf208c9ad91fd06aa3ef22f6c7d7053e17b2200c4010ed540e63b186f8857f124c15f5035859e19d440cd15726351f5e3f38fca857f01ec15f9045216e022c034810310263f84042906f05aa07e4032804b217606fc07f8819053202c425991cb11721f5c44281dd0a1a189c85c481389c6204c0ee90b890330b540fc80650512234490b87d7253e077427190b8902f15ac0b3481389ba139407582f321791f5e33a8677217a4b6c85842bf80f60afc82087d7211d204645c91dc9017138c40547d782023f5404282cf00ca012c0818069011609c4849900f0fae0a6405884b3037e1f54409880b90160774848480b89ba)))) (q (q (ReplayFast.packedGroup 6 0x1db437686c921c10d5e91f92ff24290a2e30387931bf90616146813d017601ec0c280ff1d4207e474b83a7051e208c91f92151d4a19d482b418584e6430c0fc80bb074e0a3c411923f0176485407f91150912436a09ec28d00f606141458357027a41d2111c52f0b5504f67ea813d04463c1c01b80750f7e48840ce80970d7a0262111cf5b25463e5c08c81c707fe0b940428065020a09b4028900f03e600ec95d91450f7a1efc3e1835506c20d648f987f30f46203c40481630a6a088c0c183e903ba42442ef81ea8447066405682990446089419c863b263904f601c80750f7e47447ea811504da403c0cd813d066a0d747ab8f9686bb00e403a87c310121ef43f991f3022a0f040e381630302060c1d5884f114a446c0f54357830a41d40c2828d051601ec7ea907f08c63c1c01b80750f7e474491081c900ca021416d87bd1172479c9758f9704da403c84981f30bda4c6c1aa835706ba19dc20d90871eb60474409c57d02e9118e83f84631fa917b60f992bb08cf474c1254463820a022c16d81c925d63e5c035808500ca09b4807909303e64aec3de91e711724c6c26e8675212a0b9c07581db2122138c376908e88c30c9c1a5428b830a01ec73d822784e641d20c2c28d00f60614113828b1fd20b9416a83ff04da3f1c95d84610f7a06f49a5446185ca0b54043806525761ef445c934b0bda07747ff428b837e0a2a152c50108fd0a2e14582a4871f138c45c42a583f20b544098289071e0a9478c438f85ca0ffc7ab826d03f20b54409828908ce021c03284630f7a1f0c45c934b101207742308f87071e40da233c2d5010e00ec1508ed50232119a231d2bb00ea00dc777428b85aa019404392bd0f7a22e40fc924505120a643e1880923ce44741aa828b08c638147b0446385ca022c08284dd0bca0144056819903d20fd41f483eb03ba1e4423145e580d60764075428ba57a1ef48f3911d06aa0b5490a81f9248a0a2414c87c31012019404388b9020a022c17283ff1eae0fa41f580df03ba1e442318e050515118e8e181af035a06643b58def1c7e0e3e0f581190bc90a2e7b88f6d0cea1bb47b94227830a0a2c03d828d044e3b9c16a81f910260a241508fc704da3fa2113cff103863fc47f482d503f2089c1c787bd0f86479c9228809223a4b44147438fa57609b47e34227820a0b540fc819924ea3f1c90f92bb05321efc05980ad101e21ac259805100aa3d3c7fa900100761994113813908810a2e0c2828d00f60a2c08284631e46067416a838f204609b48614e73806e12fc03a850ba5220262230c19d1ddd0a2e0df807b051a061416a81f9010e01941458813051e0e9c791803700ea1ef43df87c323ce22e49108809242a067404c81eb0a1643dc37690fd0cea43ea20dc7f308350a2e03d828d030a1184231828b21850ea6375876a8517118c16a828b02b60bd47028f6500a202b40cc8e731d360b540fc92bb0f7a479c922911d242a0a3c39a83a906ca46241fc4e7380e609b401d90229c0b0b540fc808700ca045401c819b00ea45a43de87bf0752479c3d191d1223a485431f873522ae4c82231c2d503f20e9c409828e883704540cf87a30306026409f863f08c614e4219841a88c30b540fc84611f5a0e9c889828f0332208c91d92bb00ea3e1c01b8e0488c30b54739881b06b6430c08c84611d3709b4811446185aa206c1ad81f9010e019401d92bb0f7a47cc8f388b90f46058c90a84dd081e1594230867108fe43ba702d2751da90a2e14c82bb243e408a0c2c28d00f6061414588249bfb1b8c3c245ed89e2138c80186ed1ff90a2e14580d30212043475085ed037e0b9416a808700ca37f41f483ef06aa3ef48a587db09ca4d626fec3ff1d1d1ea61ff83e88517381414585ed9cb23d5c747428b9d1e0b541458e4f033a0e3c1368e6a85170ffc17282d5010e0a2c9ab83e903ba3a8c82c87a88517022c0e382d503f2021c03281990bda066c93a82991ca239ac1448051242e02bc94f8dfd1d42133c74d80490516198c7524e059c0a0b54139819d1d4d3e3632286689d4f0e3c137901a9c0b38147534f5783b20b941ff837107d1381670290409cc31b443594e05837e01a40ec82e5011603ac26e804b05aa07e404380651c0a48449378e61247e4aa41fe911d05120d5414c80b10bb647640da4ea7a08209cc04581bf00d20b9416a808700ca404c7538f8d03ba3eec7ab921124de1f6c91f88ad101244740f481eb06aa0fd431383eb21b61db437686c91f7d3d5e0ee8f569d4f09cc04581bf00d20b9416a80871f1a077486e87a909e2138c75390e09f1b0b54043806501d6137473083f523b53d5e7dd84f109c63efc753c6ed21b5398616a81f9010e0194908923f2691381603480870116493c075829909ba49220c2c28d05aa07e4043806500f606140848105021a398474b8e4f037e3a841d3819d240245a414788a903d6001490b87c9253e142c04c418580f60614412c8251cc123ee03288dd0fde473488e482584e63fa20c2c28d03f201ec0c2819d104a3a5c152920a904b0b541c7826f04e6406a0c2c28d05aa07e4043806500f638140df88fb1d2e393c1d392ad011648041478e5903d6209490b806b0c4a47b494f818509ba16942f08ea303b645440758e9d05ce13bc75348fb851a01ec0df900905aa07e40438065074e) (q (ReplayFast.packedGroup 6 0x248a496c3b7011602349ca44998122023c35d82ab13e90a1692f833885070e7c14183b706b10a0e048808f270a009c00d839f029e0a64048808b011e00a40468f4705063d0c0d089170556090c4a4821d1db50a0e1cf8283004e006c0a78f4701b6036404583a726ce0fcc1ff83fb050a4e5c9ce428582fa24ea141c0270036053c7a3828505064db406d80d9011612641d3936709374e041f94499804e006c0a78f470122022c040808d1e864e442e885d703423b9c76492cf00c607044a0892d122e078c09b84991e8a24ea24cc4990936477a7a1c08b011a3ab414e82a11e9209b47a149d993b20f4453853a19e4e0a84813539f9d923b741ad8ee29e7b022c0468f3d26f54e7606e80d90122023c04693710b8a170c38986210d6e1e543c18408a737239c41b9264a7330244045851f09ad4e5e048808d0c02170a7a3cf47033a3d1c045808f03363aca9cac5d5036d288e048808f0d76288a9c9c52f0aa93d16048808d0b963d129c8c90b122e04e4498538f907622548cf538d8aaa0ce49c5c83d112d0d660458027003602341ac81b0a713022c04782c49e8b14f42e24f3d9e8a0d6c79e81a11d914e1e3ca8788a6fb0ee49be4f45811602347a281a11db94dfe1da937e9e8f022c047808d1dbe06847a349d394be0f444e94f6d89ce3db29bac36526ea1d4a9c2c2ab0d7625e29bfc08b011e4dfa4c2d36f1309288e1558a22a707024404685430c1a171a9c0c091011e39829bfc30705894df611882c6a6f7022c0468f4da6ce3d329bbc72b26ed45d68ba88fea6f34dd41b2537786ca1d549bac7b911e145a63909168a6df024404786bb26dd4dce2f185aca6e302440469332a6df0aac4ec536d804e03640b8536b919623fa931c3b524c54da636886f69e9b3d340d08ee2a6cf066c0ce8eb8a6cb1d0c3c45363a56a4d868ea8160a6bf0154058535d841e084438c535b89ce10542389359a5ee12829abc06503e61e8a9a6c4eb082a19fc238534b8cfe11ba9a4c11910e94d1604484e91171109e2c1842708fd405607c80fb20294d0e08282b301614d060ea818ea67f1cb43b9533ba43612c299cc2e1055e4cde101829691f323e4472532d836609e2990c4b7096a3aea76aced508d149c693885aca5ff138476a846ea5f700dc25b8098a5bf16a424e482990b620a296ac05702a94b4e347825e8f331e643b54181838e04640c052d1811e0bac07552cf8226046475652cb825644b243ac06310e94b1e02d8032a58b1e4c3c247eb8c9a1d2438c4287859a0bec3f58286a5730b340fa829b05114ab6277867308d54a8e0e9812502f14a8619383bb06994a4e0ea82eb07d14a4608280b0a51f20e443052838bb602ac0dd5263860e1032923c231069548963cd876aa43f17443b5521b8a8617020acc11f031d054e0ac801d02a548362268668a4171c6c901520981560b22902c2352035480e3cb876aa403041c05851f591ce464a8f7c52d1122154a8f0c53d0ac547761e383aea3b710c47c651c18b9a1c9432284a90b7e470435751d98e9616328e9c74b0715473e3cf83110de5470635f85dd0ee1462618c83cd06c945a61d9876aa2af0c9c1a75151909a20e493651158bba1702889c79d0ed5444632286aea207173425485bea1fb22cc31450fb8c8a43862288668a1bf1d8c37850dd8bc616ba451c52f1127224c45150c38e020ec284ac79f239d424e17583eea1231e7c3b5508f8c92191c019507f8aaa04c40dd50758a7a16fa833c71d0ed5419628f86f0861f0c0418750638db603aa82cc51f0c69415e0a58350a08321344749122a06f04e40d150238da21e1a80dc6450cd5404e18d83b0a01f0c1c2025009a51a3ffc4515003909a3ffe47487548a4b13dc2924ffd8a5e16c27fac2eb24c53f1e3a1878c9f7f019443c920f239a4844006931a9f5b1da42694f878b9a17127b9c055015d3dc691088729edb105477748e180c615ac470914d02cd3d9601e8f6181f201d27adc64b0d5d0f5616883f724de21641ea4f578972010c8fa4f4f807a3bbe2358ed5a34201d2753c04b015d182e30585430b7d3a960e98125031d3a8e33986c69d4304ac0c74e9d87ee070c0394e9b8a8617242ff85be9d2f03d402184bf013539660c78193025a16fa728d20d0fdd393e32991c09c7f07144124e059c0a138c27691029c0b444427091049bdf00bc090812308fe23ee342868b0e31209627192ce904717643b546c9a42a0e9c31dc185102917963a287848a2f1b44378446386da0de420dc429084e1c621b0c08705ae47821abc3bb06950a3604382d7074e491a0c2d217051d04f62e984d280f704f40c2807b01ee39ea113d1d3263501ee03d8227030b04f407b807b104a04f4146807b06ae06121acc1550bb206da1abc35706c23a3c9518e5901fe3a8408c82e507fe02e49ab835886c309cc07f849321b50d7615e81ad249d0d5e1ab835d01e2393a1aec27301e23c621abc3571ca23a3c05c80ff1d42045417283ff1eae396447d835506b30fa41f581dd0eda3a8c1ac91fd02c615ac2438e9c86b302f405d88cd0dda4bea1abc0ed017609cc04582e503f20d5c0ec85e501fe436c1ac82990512208c91f911d06aa0c1c1f443598096145c0584357817a02ec07680ff21b63e9402581f9251e0d541ab8823119a0a2414c924f0162176c0da83fd07d6) (ReplayFast.packedGroup 6 0x143a94ec2d102024a72a18c055015950be0428119038e477a9d9c67f276550b60e188f8a857219c24f54298bae158aa13c7090e0a1632a12c52f0aa5508e92c891e8f771eec3b8480b807e202aa10d1a70ead507e31685a50c3550763678696a83716ec0c85419838203f443a541786aa4a4aa0ac1cf282715ac0b154118b9a135a319c0e101be0fa2126c1c101ee0932318c6310c65503e0d080f1013150363a5839090170684405540b8cd21c4c2b154098cee0b3c07e8fbf08e2003c00a93b8a80f175c29d85628c6718cc3b5540586b62352126c24d00e9500e3ce86348bef17dc45787f0a8030d548fc53ff83e6092a9fec06f00d64fee389870d0b194fe638b87110b194fde0fc91caa42b0b5490a48f991f249ca9fad23f26354fce395922723014fc601180190e421c7c0aa525ba4b649b20fec24d257507ee0fe81fb0f5d4fbe43b920f229648440058162a2d3008c00c879f0ed645a41db814ea7db190c33551358e4244d28ebc08523ad4fae43f8814a5d70b6c97553e99c5a1dc234dc83706791a5e34d870d0d2d4f9e0078470a7cb41cc14e9098a7c71edc8ae53e18f221daa9efd1f302c14f763928770a7ab12a435753d18f3e45b29e6c0ab09b54f160f993b8a70b1d049e25349878e4692777c4150939274e0e39348933326643ab48bb802a001c777479b917620b49e880df0f3603841f880e30b322494310895712360f3486348bb8f3622ec284806f00da01a449285990b3e1254499892f086214b42a9889710ca20f41d0839d1226246c18c93cc8f370e8c3cd875d0e764f544a589d300da4e1482853db887a4f6643587bea7af1ef44388468a70b19dc874439b8e7e0e6c9c250a78632429a7a7c4111e9d4f5607180df0e7a1ce4310511784a61fb40b3510ba22e442c33a910ca22f19dc33f9116a7a71cec8cb49d380de435245dc8bb01c6037c49e895713a64f4448d93d5270a1cf431093d707824f4a9ebd0c707a2247a9eac91b127a22ec4ab8925079a4f4e8c58e2d9c5a24029e8c0e101be01b403583870e7e4e141f749d39176255c3ad89d2a79f0f348c593c787f2219448149d380da01a41d089d3073a244c492891b06320f34398877511fa240c41b8865066e4f1c1fc48bb8e7220b41d089d3073a24f449288bb12354a0e1de92829177244c18c806d00d218a445988bb106e21949e6c337042a09e417a83f927970f0c48f53c9906e0ce29e3c21505ea09e29e2c06f00da1b5c34d5135877644d29e1c91324ca247a9e0c5cf0ed54efe036806b064e0e32416c73910594ef63e1887708d2002403a53bb8d561ab434953b9859e472a3d8c7b12635084e389871704254ede2e781baa76b07cc9d9c2dd2635484e07784e90b52104c25c849d242622029d8d21311114ebe4368880a75b192c35b53ab8f2237f29d4c64b0d254e9e26593a5883e12c29d1c7450f0d16e62dc912ca73b16a40c35399838e04640b353978a8a4e562168718a71b16ec89c538785aa094a2c1c1290b0605e29bdc1a502b14d1e2e684a30c154aae0e3811903364aaa991c45b00ae19b232bc835107a1ebc47886570ea145ce55c8a87229f04e45884fed920e24bc09c89129ebb2b4434f8ace9e3f0c7c0be91729d931b5c539c7410f09299e393875094bf14ec52dc74b0e31293e3d0914e948f1bec37e938c9477175431a4a238e8a0f7c9c349d387464e1226cc4a909b12646321866893130cac0a28350930b178c2d5497f877a02ac162497d8142135a22ac44708aa00ca4b6c01d264524b6048808f1eb9243e39d93848933022c047823d058d101e1188352844f089c03a4283a0f23c7414e90a0805700ac24c89888057101c2d0802a812b024404793468057101c4968985121e0a0c4cf897d26de0244045808f011a28a404a82ab005625b452d402b94da28a406d80d9011600ac00d8f450b924e5c51d845d07e629cc21b83d11e3d25b60be8ee0880f243c203896d133d211e3a0884692db024404782ab12bf1aec53644078b321e6c4bf8407076e1c6c4c8913513b1126e0988554880f101c4bf828309363d142c989d312d9126e24d8a2312bd126e141879b14ce26149b680db01b2009c00d815109363b224e9c0dd01b20234521861b2739101e14189d3080e4dec9c249d385061e6c4bf875d0e7a1ce45218a470bc6293a4bfc2830f3625fc4e985dd272a3fb452f5395812202342e785c293a70a0c3cd898513a63fb639c875c93a7159414180dd01b603641f9862113a5299e06d802904be1cec3ae49d3a18e0f444ad497f8aca261414180dd01b6036404693950c364e6439c83f314be3fb486383d113a605f44bf4a5f94ce294c2f38a5e94cf177c2f78a66a73b05f47f6539985064e129cac5650f360a0c9bd875ca70b1e6c3ae537b81ba0364048808d0e1e1ce431085c6880f1e6c14180db01b24dc49c1876907e6101a9b7c5d327314d9e38188950aa53d0e2ec83b71e8529c62ed84d694470244047938493b31af4511490f921e02440478f4926de1cac3aa88e5224e1aec9c086b314e2276492fc6bf0ee53d2e36786f29e93024404782aa9e8f3d2c0ce8eb69333239c41b926c931b26644c6428385064dfc4874f438e3e42424ccc091011e266279ec1391db7496c19c49998d720aac4cc4ec99e8e4dec1d38f3c93eb08d416142838506))) (q (ReplayFast.packedGroup 6 0x195e3958656913b22742b7559381fe1f52ac8c79f11ca449c8d283c124c1563e44888b2ab1b14748da4fffa4ce3ffc47f531d843a0c6498e558b845208dc019558986321cc446547eb8a8a1faaac3d2790a1956163c886d728be1bcc83786f08caf0c643d793670cae239419b86650ea146a639591a8ab070c4c29386f4a4e31cbc29985ef24e21dd298ec737263a53a2ac0c17b036955fe31c88daa653178c994557da8c64614a74557b8bc6179c58c557989fa186a28ac51525ad4b6603792d88a9b00c42a65577874220b2abac6f904de1252ab9c41b08fd55c60da81b72adf01440aa55098cd219ac2469508aadb035c310512ba2561d52804c729201155ae0948174aad31d043c354f18a8a530a459c8b311fa53c2ab3c5450e3109060a3824106a153c639785e729e155962e7920aaac710c4a12556188aa19a2aafc5db2415557623d94ccaab716b42ee8788a3731cac8dc9424a2c7458c3aa53738a5e4dcaaacc23b0cdd555e122955586321cac1b153b98cfe4ee2aa9c4f70946134aaa8c4fd0c41553e392872b0e4e336aaa6c4fd09fe53ca636cc6d18fa177c6394c6d8bce178c636554b81ae186aaa4c08d011606e2aa3c7552a8b1cac3948c9eaa8714cc661554181d2186aa9fc6a90e3154f63928edaa1fb177c87e911aaa771d2412e86430d294666295870123314f1e9e38772aa7352bc1e693c6aa6f179c8df553588a22642a99c2650d2d46668cc8562aa630854916552fa49e1252a79c78f29e554b60b8858caa57115c33454bd8bc652f2a94c3cd24cd549e028810501592fd65fc8bf722362fd2a92d24f09b5548e2f78d9eaa431924115866aaa3f014426d551d81fa4f12a8dc0570ac5469e8d38752aa331afc17a86f6aa2f458c93950a7879a429a8d7c5db235d53c63b894f10c51545618492e0a3530c6446d91a8aa2714749e655118d7e1bd2a87c56b1d8554364638878aa17179c3b8550984da1be2a83c3190e6a1ebaa82c3130df1468e1e091a2aa0734dca80c6bb17e54a6e94d86f8a9ff53a415483f8a9fb1d241c6538b8a5a4e2c8c054fb843a5326a649122a4bb0c6492e54f98f2e53d2a1ec31128794c061899300a9ef147437854f58e7e0e743ae54f38e721e12a78c5090d7e1bc2a77c5090d7e1bda05ac053016953b617a86f4a9d70874a74c319066d4e562159394a9cf1e5c37854e58eba099c379525fa4be1bc2a71c4ff01d5538602980aea9af0c64a6b54df89e2481aa6ec2f50581536e34f8a66a9b304e4a4dca472935535e10a8336a9ab09fc75382c8a9a713cc27f86f6a32b46542ab54d186121be2a67c43722b953363a38692a9971c943968dc0a9930c6493554c785e61bdaa62c965206e279aa61c7430e3153060f28b2e8d3b1d1c34e5487876a521aa5fc2b10ded525ea4b8754a97b179c6cc4fff8e4a3ffaa5dc399070d52e63c79470a96f175c225814f0ac552d60ea83eea1fb228487e507f81560ef483f875686770c6419d47998e361e62a59c545006552c618482c8a95f1cc41e68772a0ff176c473889120fd52b618786f6a9571e543c254a9827246aa8c1d1830f4d529e1e3927322ee1e9a8bcd1791ff946ae93691ab24e552963a0869ca94710b420f8668a94346143b9549f889a2642a4ec1d3024a0642a4dc75528db239c41b889128d94e2e9c58554a92b49ac3ab48a39146525284fc27d055e09ea84ed09d0c4e427aa4cc1391519525e34d88e6a92b14bc4c254938a8e1c626d0c5ef1b4129f609c8a7ca923178c47c548fa24e518aa46c1010fa946ee29691baa44b1c6c912548ba026460c93254898272467aa43c307059146ee09c91baa90b0ed484851bb8e5246eaa41c44f09b5520644b883d230151fe186943ca8fb1c94801547b82722a12a3cc677237d48de1e39236a8ef08d43375475846a19aaa39c4870d2d51c639c8788a8df4a043b9546da32a1552a35c7250e5630ea909c03b24251dee11b877a86c307241b0428d83920a32405c0f110154ef607d93bca5ff03ec97f48e1839e2382751c4ef1d4537be2818deea2d713948b542bf81160afa9cec1cb273913662e684d894bf1c7c52f534b89de4d2a3e5c0f50f954b863ce92e09ce703d4739546981fe23d2959c0fd2565519e27388f291c70b6447148df806e237aa1dc4df287550de0eb9436a8cb075ca0d540f807e503a9e6c5db2799498e3cf9262a5a70bc49695463879a462a46ec06311b9518633f894ca89f1e54a2745b983ae16e224cc3b90931517e3c88ec8a077014481d517b8f1e45ea3fcc2e90ff151760298242a8b751544f954598cfe1ec2a2bd3b111e9515604280872025514e28282ed01d551463db9124a89f0f7c9d147d98fb2000c0078ed4917722ec127544d8e2a1a62a25c71707194c1e14d93068f6322ec3d854498a0a07743c1861ea70f07e49c354478c1a486a6e3c7330e521cbc6e345b9825a16e215fc06902060afaa22c1f305b6092a753c1031d4d510e026913ea88314f42e0543f83ae0562327c64f006546fe39291bf0ee150f63cf86f6a877104c25a849c8b7b04b42de912ca8730124332843c8bcb0fbc2f283e8a86f13f42dd861ea86b049492654338ca2129c35748c18baa0ef4889480f8402097a112c4e10cee198c0f986a111862304462880f10e2479c444846b2636002405d82250d7a) (q (ReplayFast.packedGroup 6 0x2b40cf89cf13a2270c4b181fb82fa4a320cfc7230eaa23bc45b862901fe037c011912d11ca22641fa831929923b6c022819f0782070c0fd897112d214cc2b7835b1ce907ee036806b033606849cf419f86321c8c3a0875511ca3b6ca6480df004644b447788b711ce0fd403489370c5203fc0fd877f1e4a3a647f9819f055a237a4fbc7230e821d143aa88ef116e239447383f51f9a0f043bf862901fe24dc0fd88a110961c344e789c322361e9c24b82810d6d07ee44c883f1142212c41b805f06320d8c1b28e9f149227dc299911b251a49b493287a70ada07ec20a84e7008a0b54a174e9f9d3e07044508837257a1ef43e191f3101207a48c0819b251a580a74fc06f00d23a7c33f8ea89f9b1e549304e7580da01a473a8fcd00ea066c94c54b7922624f44dd89a5296e5a3ab4bc13923015a4e08d81130aa952de3a287230e1e1d5447388372d265a5c48d80190046053c8c08fed0b9652dc2b1969b92561144b4cc6b912895a4e3ca83b72d265a5e49996958bbe24dab49c70527815a4618d83acad1f24f44d289bead1b26fc49e568b8cfa46a2b44c7450636270ab43c52d0ad951e633f9478ab2301ac1ad8fa8937726944dd95910b4548f691e8074ad0b05ec92c5591934a24f43cd8739137d48962e79224937f255c2f389329377167c4a849a98b82037c011876b076e063a4d2c5910e7a25443a187470e961c8cac889bb0eaa239441f89bf134a038406f806f07e626a418f83d11a360d8c33a867f21e556463a5891b0e4624f43aa88e7106e1d0cb4283b72d0e24dc4ab85e32b215a1e1db87050b9e4242b42cfed23015a0e3a1806f00d6150cb4156818e965a02b41c60d0b195a061ca93beacff01bc036904b0ad64142b3ec06d00d61c54386838cacf701b4034831104f959e618d87aeacef172c3b556758ad6235ab39c791274559c618f83c306c559be3cf830d0de559b6037806d00d61d24b198715072159ae037806d0d2d4ef627093bcac031774b0055a38766568a993c5d7264d09061dd8240acd31e5c96442bf83ba0afaa38c78f28e158a62e49628ab57173cad551f780c647da1eac1c307a907f607b81fca7df018c9f74ed58382580a46bd3bd2296235c00980051da9599e184823104fd595e3c985c92cad51c639c878505e651c2adcc3bd2b71491e1dc92468dcf1d043738786accb14cc0be85acacc719a4a908454acc304e4936565f87721daab2ec6090c69596e3c9876aa0c71b6483154c785ca531ab2cc793243d0f861f183e101d5595e3008634acab178c8c55653811a022c0db5651877a02ac11a94b0ac9f023404885c4ac9b0e2c1318390ac973554af456498e1e1c44097564786061b5437a56458e3a4f42b21c1030161590632384490cd156ce2e795b2ac7f0e1c130866b2c7b1c54386838aac7747943df56398d1a1c62b1bc3c7158158d60ee83eeab6756cc2e2860b03ae03aab19c7490d3158c65ee86bd19611926324822d0cd558be0dd81b7023e4b52b16c05902a957eeafd8d58ab53151421755678e96559a6e3cdc72b51588e1dd81bb036e0504b1154a1878e5284932562b8daa585c37b56298bfe486ab13c29b07f1589636786b0a9271d1ca495623811a00cab10c7630375581e048960697ab0f341e38bd4ac3f0f1c1d6561d9aaa296ab0dc4f70c4156ae0c595aa94b7150c52d5619a66a170ab0bc2e105ce1ac2b0ac64527da1b3cb09d3390d6158461708296ac1f074c0b9560d80b619a23e5c0430f95582e0e9812502e158260ea912cac0f107c01956058bba23e2b01c11302c558062748e04aa87550c66555ff885612c2afec38d071207640b9559d81a656722d3c84b11b6169c1d65551aaa217128c4c7312311274e2b589d2abf7347c1e18cdcabf3191488886b504065792afbc32710ad57d61938a5a90af215c1c355f39942178c6514f7ba9d23dec8c455f1831217029bcc72526f2464aaeac7491aaa1c62adfd5bf2ba957beaf29110abdb0e34af5c1290e3157a63a59492abcf19ac38a834aabcb1ad4af1c6d5052d578633587150c8e19241a895df828200caaeec329065600ca6aac32d1aa9492e02a924aabb70db438c55d98afe15cc38c55d78a8656ca895d1770ead355619780329a371c9489547778ee21ddc3968d1b078e35523ddc7250f75575667683d11951574e0c585c4aba30f1c3ba9281075d573e22a874b0a8e0cbc38c55cd8baa444aa06c5dd237d36f6a24861f0c32076ca064db58eee4cfc6da85e31b7931ae681926518d5572e0558a70a8df0f1ca3783ae99230f1c1e68c90ab930f1c1d555c787862ba2abdd57b164a17bc58d55c5965a177c59147d980ce1f62ae1c74d0e31570667083d1193956fe1e683c7193156f60b791d8ab77210c47f55b58e7e56d2adcc5d50f3156de09081230e3156d6197838883734b540dc55b38b9e16fa8c1d265078e460aad8c31b0632324aad7d39b24e53f8e85483a71fc50a360fc828cab5b027c0db55ab8a961702ad4c7271b49569e2ea8a4e866b0cd42ab55a5aa9e1d42ad1c39f2129497e39288fd24bd56861e683f8a72f15149cb842e9a7f14bc2968d3eab3f23fca57489d8e5e22743b8559d81ae188aacdc6bb184156663339424ab2f1ae460255958d72317a8b7c6b91815193e3cf916f081919363a387190c9a193a993c44b264d) (ReplayFast.packedGroup 6 0x764af68a5f02e55b6e3ca83b507be403aa1fcf87287e16fab25d64b00655b663a186170f115b5e1d28276adab141427e8f5aada71d0436e8694ada3150caff41ed8c4e07b2b67c2cd0fb50bee17d92baacef1c7cb3b56cda9e641bc8bd53af8bc64f728b2c7290bbe459204bc1a1007e03c404b86bd281d127e209849f275e10f2b21c04b2c855b2e0299200ad930f4418f83aaac4b192cb1256c78992014490056c5823e048c2e056c38bb2158ab60c39508c104f628f813cad7f1b3c7ad56b383425acab5ed0c10cee411ab5dc2db04a13f6e33b96889aaf021c0428fda99d7355c67583d1194d51662779458a7b700f420984b927b65adab5cc2a109722a5ab5bc0ef00e9212688f83c310915ad61cc825d04ed5ace0cd8ee0ad6300b40a756af8232058ab55c6452d555ab608c8182ad57585c98756a9876e06da9aed35d052d5a9e27e85bb27495a960e08072ad4700dc12656a1a6ba385a17dd2c105f55a7e20a84e708d55a7618f83acad37076c0bb5699810e021476f428783ea0a6c14351c99d6a3abc8e48eb2ad2b00c40178331084149fe0e0927f02c121be43787d2ad1f2adc55985e7157d583e092960ead1b01340aa568b89f6109423f56899f7e11acb35c00f2c7700548e554df859a537aac8cafb166a0794546553d89e2139431454d389e21b321b3c06300ca0d9aa5dc3b5060e0b02a5bc4a91f0d51e62e486010b81514608e8174a88307640bb543d85e2203aa17d45122b9508e33194c88cb314b48d4865929914f8e9328be6a73f137c287538f80b6090a9c5c5230f3a1bc29b5c64b0e314c3611c901aa533052c9505261a6d61dd292ec4fd0961490e68783d119a548963a491758c961a52885c2810f4d4356a6986d30d5d148629092429f530ecc7d450cb895e16fa82fc6bf28fd3fce3cf83111e953f361c9919c9f530e4c2304f91876a0c343cf84089ef7016cb034f3da7c6464a754c7311ef53a7e2d48fc89d3319fc33a90d69ceb1cc48ba918a9cbb00e408a819b01ee060cb1d80749497042c03481dd26192926273841508d1288e14b82110d5d205e0e7881693a3041c27984c9015e008425849cf8c8a1ac24e6c6d10de51f9636886b08c67172ca2045698f2a14de1db853681c7038c49945378e3e208a0aec72b139a4972071c5370ad2038c3c780190f3617743c4893d0bbe0d5449b859f0c6605741db922488334e3c936415d925e244c7f6938a81c714dc1aa891312a24494473883701c60e94a74821500da01a413d40e392a2168c29b873713a2038c2e589cf0fc9038e29b815d02be15a43ca893d224a23bc45b88e5113220fc47388a1109620dc4898319120a1cdc00c80e301be017c30d9695126e1e24299911b0782247c9e1862911b615b427384192aaa1e9c4fb81f701fe0b5402291de8fcb244c3f2891e93a315a43ca8951224a239444c88e7106e14dc48983190b461cdc00c80e301be4ddc1e087890bba186c2b785cb139e466229bc0df01c614dc30d85dd0f36168c2e5891313a2247a4fdc7910f1127de394925a93d319b44a24537927a246c48f85370bbe24dc48994f90b46172c4e8c9510b461ca43f289cf88965a6a4d2d69912551f963a7925b0b4604c48f045378ad224f403580690f362544489891b0e52449451188e711ca249448f88371132079c92d926503ca14dc02285a30a9e04fc3f087e523e61f0c03a88dd1cb915a64e78933003226944e8893d0e9e038c06f862112ae179c2b487bb074a1afc8e749d1927a255c2f387bb0d7e59ac4a54569a24a2394893872900de01b403585e724ce1eec1e086bf07220c5c88585688cf31f0c03a456980de01b4035905f1f2219e42b487ae934b24f489288e5224e038c06f862113a226944ab49d1927a038c06f862112ae4494472912700de01b403585e724ce1eec86a905107821afca3c83870d2e276a4d2c06d0bce269493349cf927a25444dfc9bf0f352696ac8905092e30c6ca9e478189ca079c3ea42ad8aca168a00cc019055a1e6c4a842ad8032254439e87392d19006600c8925055a24f43c089370bbe178c4b84781927a1e042e7896983ca241a3c0c72312261d54473884b055a177438785c102f61e044b489a493770f0cb4849a592661d0ca11895692d3006415689130e1e17742e0817b0f020d543a780e101be0e941f4891f078626ea3c0c93d0e461d54473884b12d2179c3c0891a92d3246c3a589692d2227a24b4c74b134a25a24e6c21504f1270e1e189fa937701bc0358fa10ad643024d4c3c7138514de08985370add26961e389e8855b0ab400c8925236e0f1c48f42ad855a25c64ab8743126525a63a5874514950ab615687818e8a255a156c9570e461d3c00c875511ca20fc1d2806f0e82244c492894b12360ab43be8781123e0f0cb3890cb0cfe4302156c06f00da01ac7d490d520a215a44a5968b1235006600c82ad12ad258e24b86ae855b26ec15694b70f761afc03689bb0e9e00644d2874d00de1a5a156d4b7137601b403594bb078246da0cfc84b2d210066a5b89bb127a00643be87230eaa23bc45b86290a1250f200cc9bb127a244c4d28795296e1c143878019033e173c4d4419f80321c3c06f8023031e17042e587230e8a067cb4489631e7a27320cfc3191fda3b6a00cc7230e8a1d5447388a101a200644fb83b5076e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fba2c2c5810b0a46f2740c10124ad39fe73f8ac29cd7122c7354e7fab8e2bea735c68f2d16109406c82f10d7e01b46f491d31cd60c9c13f85750906164402982332c5e136cac88e7f1d023a0c0f28ab7161e53645994e839a362a2a740c3c707ee42745704e7f952a1af45754de9901e09fa0abc68f03ea5a2c2c8815695872b0c56a415785e21a3c0fa968b02ae37a400f825f072a05bc19391d29bd30bc434781f5084a5a2c353815701b201b4aee8de925a6203c0168f9706ae05441a74e7bab7e57ea73cd12319b139de65183d119cd37ae1e88ac29bd31c842b895f49b9337a46f58dc89cdf03dc0f441578d1e07d4b45857502ad302635c8c089cdb526458b4e098b161c620abc1f5084a1a3cb458565037a0364036815722721474ac696f1259209841338269090615ec2b8857d1cda4b4c00f802d237a055470e8e091c46379c6e98ded1c4a0b5c04380fb0226138c43a4e6da3a61c2c6aa8e6d099a029c1df876a9cdb136c02e85db02a539ae6aa91d282af055c184930882af1a3c0fa968b0a8639a488180d30166055c9844de3953229d409c8a8e82af1a3c0fa968b0a8639a4212806d04c2099c1348e6b25a6007c01681570af646f47048de31bee379c6e982a10342237a735c5431cd203640b791d31aaa120c0a9805c9cd3173caf84e658f225b620fac68f0a0607d423f8e6388521ad272ac6ed061202c40568e538bb6134a726cf931d9e3e04b5c8fa49c9339dcb5c8e4c83eb1a3c1788f9d0ec61bac37486b50e2a1c34106825f06aa05bc8e9964d04d60b0472a81f51c923dfc72984832051394e01d80750f7a491472992b909064212729c4832159392673d8e531cd507d672481f51ca6120c73c4e5389063a0a0fac089037a034c01d81f501f6137c03a92b70f8e223428784b3096e394c16682d11e064d7c83d4e539ca64d7c83582d72145394e77f82d71e1d07d607b803b00ea394c70681f505ae42a2729c7c5106641c4959908083eb00ec03a87bd248a06f40fa8e811c1a0a3c0eb8fe29c93159472490151cc6394c241902a9ca7022426f8e529cc7398c80582d12019398e16682d72021394e03081bd01a61f6c95b87d5229600d40028037096602c40b38eca9c9302240de80d31cca398c7298e6d1cd20b3403184df02021f5490384b326be392272ac565037a15d474280891caa39fc7328e6f1cc6394c73682cd09d2018c25a948c9cff022401e8e7d202a40f473f902509d20b5c95b4e55837a012472a8e7d1cfe03dc740c06100ea38343de90bf21520b5c9a24e7f811241c484b908101f213a416892b69cfb03ec9d8939e9cab012472a8e7f1cfa199472dc4df096a127a72ac089037a395403197151d023a1c16b80ff096a137c3ea4e559caa5c5c72d4e85837a3a127bfc0f901f642da742cf7f00925c64b8a8f831d095c667c18e7aae2f04047064f9d8d1e0bc435a8715041a097c0b791d31f2f099c9844f7f9cd600f47bf4f8381ee01d43de924523e605947ce92b91f2d3dfe07b80750f7a1f148f9883302ca3dfc9598f829d073a0cb8ac0fd1c195c4e20892acad9b01440ab539f896a4e7aa2bc2dd25dd37ae07d94571bd558de93c850eac331cec8bac6cf22e9585e43a93ef2b9b004c2344ac3ac6e2b0aa4cd499157d563e51186b2912714bc44985aaaa930f1c1e68c92a9eb187c06e80eaa91f2a1c35c8a7e9a0f32fc68183c31a7933266838cc90786350a9f2d617275b1b5437953918a5a4df6ac78552a1370f1c64b4f53807645123cdc79727021b44b6694f30de21774316879a94db052c1dd85d92a9128a68919177223d253e045808f26fa263204ac095011e3d244a496250d3e253a4fac08b011e426a4ecc31125c126364ec898c933f1c84ae6495f8122022c26b49358f2253da06ec0dd01b20244046961892630a8414e8f5287370c243794095873625541d080949253024404793ac91931c4438a869287370e6c4648309271227d43b18a6d0df2147435c8a2891933d241cd895f133d167601b86a52d6e23243e3439b8736036c06c808b004e006c046893106b206c43b1813102aa53d41f48f450b3a164c494895b1246245c49d891d126a49b42f7948f106916762ce94b887370e6c0154931a722242c48b85990b3e168449a89311282467c44b883d27ca0e6c0f28928a7cb460448e459d81ba03647a2859d0b26186a78bc83729d1392e9f28f169c935c4c724829b1c955c4e14e82a11cc95c463cb86f293eb022c04789f4a89b1c44a2653918b3e4e42b87ceaf0cca3aeab86c6210b921712b85c3110f3e4c52b84c091011e1ad2b83c19d03d55c162b28172a7531d0436b93a8812b02548cb57038ec65342a5fc7630da252fc3f25701806200bc19842c7858e041405756ff877208c4160431d8c1a4ba2099c31d02660ce2b7ec2b3249d5bee17986b0adf31774881402ba6fe00aab7bc75f0df15bd608981cf02c5093e0f9824ea44f1cac91394e8ade71ae458456f186124b22b77d1a100f1133e2678f72aa0f18e4a8356ed81f64ad230ac61527555bae55e821d16715ba636d86f2adcf1d7ca82c5272a095b9629386f8ab8b1d9438480dd2c9e186aabdd57b2b8a2cd2b71c64b0d615b36368878f29ce5b3437956e18786447c1fc94dd85025372411c71f077a208ab6fd5b700655b7638f8389071a) (ReplayFast.packedGroup 6 0x3af284ec101273d426ea8686a29f03025433b86751d7a4b6c7634253839a018c1ad8f81242248e491f801104a53e06005800d222d398e08082cb05de0bac7588eb31cc63abc90a91551f01421616582e305ca3ac475c81f906b63fae12987ed273117b62ba8ec287033aac1c08eb88b0b021c3478ebd00ce03b406b80d301aa033c2c28e47021640947608eb509c20b3414d9207038a3fac761458581da00ec03a87bd0f8a16144198eb5059a3e022c2c10d1d82161427084e51d7a1a3c7634585821a3b0407680d701a647cc438803b0ce2021c6f085851d7a4bfc4698fa30aca004c3e188090bda031c16b82d91d723b1c343868d210a3aac2b581611d860d543c1934f0c420fd484bc62503dd42161c08179024e57aa2f6c06122a622e475581bf03863ab475c8381254516160868ec100763e8c33882150f8a231c762837b8d42120cb87420d8212391c01d810d1d8203b406a81c10bda3ac410684df09c2161475f8ebd04be5a2c1aa856500ea47540b2420d81da0424723810d1d8217b475881c10076021c06b80d51bc2421475e820d04be0d5403a91530f7a0b5c8f98eb902ca0dec1c185652ae542160848e470382021c030810d1d8203b406b80d311ae15ac95d85651d861ef43e3923b1172223480a82d91d723b1c3c192ed0c41083607681091c8e043476085ed1d62082c106803101ae37845f2847e8b0b378426f84e109c63afc75e8ec30b0a5a2a2f6c08703820b542f6915325d60d5427184e51d6e3ae47618ec721030ffc9a7507b890e3b02838c1dd0f061aac835d70d0c4540f63d48eb6a0573adc1318eaea05309c4757502580d20424075501d8332063a80bc1c305a222e280ac08705ae4842808c2cf05aa3ad497c8eb2a01b13e43c1862d0c41108621092c6a0173adc1ba8eaa9fd706f40e081bf1d563ab42bc812502e53f9e0ed81729fc719dc7624fad80763e8a7d2d0452a1d292e2768a4b1d853e8e07d80749f3b3ad47cbc2731d6d3e4e08085109f071aac7634f8185360bf27bfc3751d6d3d4e339970f255a5434350482985b20a2441486c69e8f55cc75e4f1b86de3ada787c0650fbe472c441801509413a8e04393f69d233acc745d2931d59398e7458e629d1f00549d94e8b82020b74a2c4a4b89ce138475f8ec10122292a0f8c2cf00ca472c90381f103f20a6470b8eb29d0719d411394569cc7391c138c2711d6d160e7608671059e089c04a807105ea378497784e109ca138c75e8ec71d8601bc08790451d72501475581db0b05089e001800d044d392604484df25dd160e23a847b012a1a14338806f0b060d54b5d91e70f7a01d401a8173025257522c1c1790b06049c47d4dc99d8a3196169867309c248c4169810118ca0bf433988c50d761a82632c2d318ca20aa6daceb505a60404a2c8eb11b6a37061318eb69b6b3ad476282d302023abc01d80750f7a319643e8ea2980b15e47614bbf837e582c75648bda7663af2341c67f082213bc23844d5a2a25a4222fc3bd013e06ea0fac79101d6418c98c93aa83730c4c37c810b04fd055e347850302ae11fcb458e6282af16642ca85710d1e055c0ee847303ea16441f383dd06de0dec0ea83c101a61afc22f806d048a120c2438f8d177e135410082610df25bdc3b0876317ca18dc35384d303723bfc11b919d0162588c09895911b6a23f447f88bd180a532c3418d1b1b8106e610a81b9058a53840da81311b9220dc7248db511fe22f463286b929961a0c59b4c659a360cf46324e499a2a0cf435c8c669b9323f46da8abf1682526c58b41b9a6a2517400e81b91b9136d63b987251b6937267248e5522e513560ab81dd03aa07d41bd8bbf09160dbc26a827e977f171c90d86a70eca296a26ac15703ea0f9c0ee868f09063e34243848b03b211cc2c883dd06de0dec0ea83c1037a1afc22f82450dd6135400e8035061237245f286370d4e2efc7298e6b9caa393655086bd1609392672a8ab91622526c59c4e1f8d7645ba68acc851b26526c6e24bbf9c3e11848ab8fad026201447248e6b2b223934a65884b0ee623fc45e86831a2a36bc5df817d064a0eb2735d5911c9a301644886bb0d7230049c98c049cab1aec35c8a969c3f054c02e80931bda39547418e1f1ccf530457a4e55957e2a345a094d9162d387e7418e4d0ffe1aec0d18a9302fa2a726e4c7210ece1d94ab881531b9237b67358de289ab055c1b7837b07060d540ea81d9037a034c26a86b50e3244e439087670eca0c2426d80ad2ae204447118dd31bda387c07d936289ab055c1b7835503aa07740ec81bd01a6036403686a7041a00cc1848e5502221352726c8fd24be36d2724c35509ab13547488e4d1d1e399c7248e8a9c9b135407d8e4d202e3f9c7a98fa29c9b4d8c7264e91a1b63a447f5901d21c6433c9098f1a9dff0c24b7f41f58da2121c0fa4e6b8d7645ca0fac15703ea4cac37c4427ad663d1a0fac79f07d5055e347850303ea5a2c2cc8e6502ae1d7c3b087630f3e1e7437586e91cd605bc213858b237a4b4a735c68f0d4e5a2c7358eff06d62f9277fc68f0d4e5a2c969820b17c93b2e5ea8ecb0d763b3a675cceb1a3a0f0c66d4ecf99b2354c1e18d189d971aec743ce85194a0f446744e85879a0f1c64a4bef99d60f3484d4be58af615c438c4bd597aa2f5c5f283d117fd2f565ea8be30786)) (q (ReplayFast.packedGroup 6 0x139c75f45298a521a9c36887190b121882467c587222d20c60f185f9024a3ab40e4927f1d6201940428129024e0c2c6f087db119e3b0c41884e109be3af475f858711f65a2a418c1e3024a3ab40e48085061649fc75880650bf21f6c0138023041a233c76188311d824c3c8aa48cf89c613b495845f98046009c10680ed01fe03ac27c8ec083c7049475681c924fe3ac418581110046009c1068ec7280203b407f80eb1d8213d427b8ebd1d8619fc3b781e3119e534a0f1c0ff1d8213dc76184f31d7e16a405e91ed1156060c0f185f8a8033b1c0928ead039249fc7588065010a0c2c9f793f72422483ca0085650afa3af433f963b08e150060928ead010a0c2c0e4927f1d6201949fb926f115a50047619413286b19d476254138ede0c2ca695401a7ee00bc1528ebd2d3649fc758867f024a3ab4042830b039250029fbc127024a13c427784eb1d863af475f915b2d154fbe10693ef0e8e1d240bb53ef8252049c6f0936aa4ff3dfc93f53b189de37249acce470f5a4ae63398ec4a4ff04a4093802d1bc2097c93f8ebd0d131a243488718a4ff37840948127005a097c3438ec70ce20494756830b257249fc27780ff1d8213cc27b8ebf1d8610542d4935908d549fe854927f1c8d4ae66f08129024e00b412f86871d8e008c013820d01d64ae47238dc902163b0295cc0270046083407580ed0252049c016825f024a3ab4185927f9bc21a1c76384ef0ce202145df87ac86170b2c93f8ec7005a0c2c95c86cf04bd4e66106941502c63b0c2b286210c5a45bc08753639d82042c9a8d2bd1c8d4ae6185916f1d6a0b4495c534f805e00b4969868f0d4e0cbc9a7527fa4fe0c2a9a7d5e9222d49fe1698fa4a127059c8a68a488d0f1a1cb1c430b9d620b3c75a820d004e0b2c93f90251c8e0b6c75c802301d6404476082d51d660b7476380cb017600bc0168de11c2e1aa418583e921260cbcaf4878324261b747618129222e3aacb3a8ebca4ff008c75890111d820b5475982cf1d6a0b6c75c82dd1d8e02ec1658111041a37842828ec3269e0fcc1f78355065e0fd41ff86a90c4e57b41c2927f1d554d3e16e86e31d8d404616e8ec7041a13e480852138efe54fa43bc7850e1a1aba1bdc2cb09c608346f0943506e249347568177024e151c2b2857d0afe3af438c837b1d7e16a45248877115617f4856c76d07e50dee1bd8eb50d4e3b1c16e82671d610dee16982cd06f53fae0e88bbf06e23ae22c2c67505ba4c6c40e888d10b6161246cc2dd0ad619fc7f5485589ca13bc2758ec11d7a3afc04888d886df1db40e0835501da033c75a820d00e2043c75b836f1d7242b41fb83d910aa48ec1319212a63f073403180ff0f7a002c45c82db05a23e94758531980764c261308eaea5ff139416f9210a5df51a476152ed85ce494a967c087263d47569f78468a14747349c3420da3aa391c10690a2a3ab475476080ff25de3b0c922d2bd0f8e48c644694689f2f122c7234825810e02249228eb2841b47547608f971d56074c7568085037a0834758806501fe076475c82db03b620947614f97a3aa3b04270820d1d6206f407f8f970ad63b0c0ee81d71d723ab496782db06b602148fb4f97a3aa3b0407f84e1041a3ac403281bd24623ae40ea8ead010a4bb47cb9211241e11ba7cbc20d1d620b3c75a91d51d82138407f88d71f2d4bb61068fe31d6148c68ea8ec109c203fc1068eb105b63f8c1294f979f2e391a8ead1d50926391a8eacec501ee48c41068eb1037a121c75e86772d120b6c75c92ed23aa4af297cd3391d653a0e16e8e82a46302f497792311d854bbe1068eb1037a076c0ee8eab258f4bac75c52458d563afa918c4ed1f07121c75e437b9f063aca106ceb704d648c496391f3248a06f40ec81d525da3aac9678ebd06f6058c763820d25a54bb60de81d903aa077475592cf28263b0a963c7bd258e4a8a96dc2d305fd4b1e7d280f9257949166e08eaf1f4a42a4723803b06aa03e403a87bd23e648c40ec81d5248a3aaa95ccf1b1d714ac683d8ebca4bf15ac237437b86f6497a951d0a91c8d497e85492309f4b45bc75a437ba152077476184f103aa3ab404281bd1c8e03dc7d2837b1d8949167de8eac85f7391c75c83f705a203dc6e08eaf00760bec14d8eb3103e06cc75e86710d563db475f52319c8e03dc75c916f1d6a4acc4178dc12476484e95d8eaea2df099c75b5155a5623ad27d2c9d31f4a3af21bdc0e51c8e02ec16c82df05a63acc75c8eb5041207640ea81dd1d563ab49678ec304c23abc01d8075228a1ef43e2835523e6231c12f94150ce20dec75e4fa5810a4adc7c0c03d1c93120c75d453180de025407592d105960bbc1728eb31d623ad40fc8f812636207442d85308b0b0b7426e850109ea13ec3658ec31d823afc07d8e490bd61442106c2091d6608047578029004a083434785851f4a3af2106c2091d6608047578565006200a401291171d7a15ac761904503ba0834806810ea2a71a3c88bc50308fd438e16c8ec7059a3ad42c2820ca057032c05d82cb00da025420a902b0ce206cc12f880f1d6600b475782cd00763ad403a87bd10e211a42b290bf1d5615ac10690451d8542fe0ec8178a05702ec7b6803b205542b616882df1d6a3b1c08684f925e122ee33b88ba9ea73aec2088f529b9309a46e48eb4a15309ac75b50a38916) (q (ReplayFast.packedGroup 6 0x18c18581e309ba140427d84f51d863afc76081cf011203fc3ef888d09064e7c75d41e38b12452c3e1848b1c8e078c75886791d6a120c7b28eba8fbb3784272934f1d8d19e6013820d2605078e2458e470b12452c3e187ef239a0c2c3bf86791d6a02f40f14679861619e403a477f9ec219e6003824a8b1305fc75581c10b11072e0e58ec68b1305fc755811102c1078e0bf8eab00c60c2c088802f0b120b8c17282e11d623ae475981cd010e078c90880ff20f518ee3f693868b1305fc755830b0222008c013820d01d640940768e47038205848fb8587a296000c33c4529a2de3ac20f1d1fd247e059c99e9386830b1fdc91f81f906b6092a0bfc30b022200bc6f08125024e04a4756808502fe14a40c28ec705ce0bcc17682f11d6a3ae47598eb101fa0e9c03293ef03c63af44678ec31c123afc9ce84e923c5078e0bf81851d8e0bc475881e305da3acc0fc830b1fc64c6a0f1c17f030a3b1c1788eb1024a3ab41798eb905da3acc1d381f9061618ea0c2c17f03c63ad417082e31d663ac40c288150b0e19c490a4587830a20540bf81e31d6a0b8c75882e11d6607e445e817f03c63ad41718eb1024a3ab41728eb905c23acc1d381270d7e03a4017847f22b63f1c7618ec50ede19d468e4185824a3ab40bf81e31d6a0b9475c82e11d660e9c1718eb103f20c2c0c241e38b0e3af40f18eb102fe03a4017825b0afa11fa2c3c1e31d62161c7238061024a3ab40bf82ef1d7203f42948085061613bc937883307ee03f496d4587824a3ab40bf81e31d620bbc75c82e91d660e9c75c83f701fa0a1c1328eae83c703f429481251d5a02140f18ec309e2161c723943501fa1622366c0fd0cfe16269e290288b0f14a4298ce831d89078e185820d03c6139427793f71d823af433885870902122475d8e471eca1ef48f3825106aa05da0f1c06501fa14a40bf81251d5a0214185926f106647340f192b31d71078e07480d505d63acc0fc93b303c63af2294c125037e3ab20f1c20d039714c4762417f82fe3b1c0138023041a162407581cb09ca149c76041cb824a3ab40df81cb02fe3b1c0138023041a162407580ed24fe3ac40328085061649bc45681e30d99072e2948ebd03963afc338858b8afa5a2a0f1c1251d5a06fc93f8eb102fe3b1c3b6943524fe3ac40928ead010a0c2c0138023041a162407580ed03c623cc75c452982fe3b1c0138023041a162407580ed03c63ae493f8eb100ca04947568085061619fc27781bf24de47e44568355215a1b320e5c17f1d8e009c011820d0b1203ac076927f1d6201940928ead010a0c2c27585290eda072c75e867f037e1f720e5c5290b1204a4093802f1bc2072c23f874126d5072e294876d02fe3b1c2758027004608342c480eb01da49fc7588065024a3ab40428127061615948ad8ec3039616a43ed88ab0bf914a610681e31d7214a40b683f28a5314a475e817f1d8e13ac24b8027004608342c480eb01da078c75c927f1d6204947568129061600bc23f8671165241ac761452982fe3b1c93f8eb10cfe2efa0bfc027004608342c480eb01da078c75c927f1d6201940928ead010a04a4093830b005e37843bf8e491d7e3a3c2c585290e321aa41f98eb306aa05b40fc911d102a48fc90b887f24220a3c0bf88308b1708340f1858b1d713a3e6f0820d024e04a40f18eb91c923afc3bf867111f62efc75e4e498d4e162c38c4bbf804e008c106858901d603b40f18eb924fe3ac40928ead0616139c5948ec3037e02148fc835526a52ca604281cb11e74b8c8fc477f804e008c106858901d603b40f18eb924fe3ac403281251d5a02140948127061600bc6f0876d0efe1e0c38c8ec303961a9c75f84e90b521f6c3ef88ab110617f42b288318c96128488b84151d79162e3bf838507e516262c4927f024a04a407f85f91d8213dc27985c70b151b2607b8e468b173ab407f8ec109e63afc27b8ec30b5213d476386971d6203fc76084f51d7a19fc594458983c63ae42c48eb706e22efa2c4c4dd24fe3ac403281251d5a0214185926f24221f7c8e6920f11060a34763858909f63af433f8e8f09ba11aa2c4c1251d5a021418584dd24fe3ac403287df11060a3475f8ec709ba021418580650fbe220c93788ad0b1216a476185011d7a19fc363458989ba128420a84131c923af2146c4dd0a06141427f8ebd1d86162475f41e3a4fe3ac403281251d5a021418581c903c617e414684dd0a06141427f87df1d7a3b0c75f88830b1316a4479428d83c617e40928ead039249fc75880850252049c185820d1bc20a3433888fb1d7a162c75985890d563b0c75f84ed0b523c3a2c5c30b03f21b222c4c6a90d561b7438c87472e1a1622146c0270046083407581e30bf20494756927f1d6204a4093802f0a520a348aa8ebe851b00bc0f1858b119e3af42fc81251d5a021418581c924fe3ac403281270252009c011820d01d614a43ef8883082a01941068de1094216942c487190d520a322c4c77d0b12188a2c5c1e30bf2049475680850616072493f8eb100ca00bc0938129004e008c10680eb0a521f7c441883123da04446f08ec325623afc2d4939d074e3acc35487190942105475e858b222d4ac6756915580ca1aac146c28d1d6514a66f085291d8613b42748ebd1d7e382688b86a71c1114a61068de1119e3af42708ec10a52) (ReplayFast.packedGroup 6 0xf5613581e31d7a04440bf8eab102e1fc443d828d1d62073c2b5830b04ce3ad423480fd001e48e2135c28d1d6205fc75581cf03c63af42b5830b06aa45bc75a8eb701fa09ac1318e471d5e00ec03a87c70b124adc43d867127cd0a361468eb503c63af41ea8ec70cfe131c0bf8eab041a0f6429883550f51131e0f18ebd02fe3aac08882e105ca3acc75c835b0c76205a1ecc1e31d7a0f54763867f02fe3aac0e7856b0616061a1eac825051a3ad417385f902fe3aac0e781e31d7a15ac185811110e90a360bf8eab039e078c75e856b03e3502476241879f7e59ac2384185830a151c76381f11d6205fc75581c7010a078c75e830b0222008c013820d05ce17e40c380eb021a3b042708eb713a647dc761835506b6420475c41878a8e3b1c0bf8eab038e02140f18ebd00c60c2c26e84ff0a0a1f7c75f8ec310f6061a0c2c5471d8e05fc75581c7010a078c75e806306163ad407e828d0fbe21ec0c284ff0a0a3afc7618187882a15ac23441859d6a03f40bf8eab038e0c2c0428063051a1f7c45781f11d62061c75b835b1d720d540c285471d8e083485d8ec307e6078c75e817f1d5615ac2a38ec7038e00bc1068de10eda1de42fe85fb0b4a16a475f84b107d20fec3b58627098e3b02146c17f1d5607c4758818706b63ae41aa8eb5030a151c76381e31d7a083427690bb1d85061e75a818503e23ac40f18ebd02fe3aac0c38eb9051a292c46a8e46851b3ad40c38eb901fa151c763817f1d56071c04281e31d7a0c2c088820d247215942b58ec30a0a1e0c80686210c5e1be20c3c18501fa151c76381f11d6205fc75581c7010a078c75e80630616008c013820d030e4a7c93788eb07aa21fc42c85650ad63acc761828d01d61aac75f841509421694ace876d07ee0f620c3c1e31d7a05fc7558023004e083426e84e101d63b0408594051c8d061607e85471d8e07c4758817f1d56071c0f18ebd0616044410682f305da3ae4759835b074e06141ea818709da13842d28ec31d821b9431692508a8f07c4758817f1d56071c0f18ebd061619fc27785470d9a3ad407e869106b620c475c46cd8a8e03a40f18ebd03e23ac433f817f1d56071c088820d05c20b947598eb903f242141d3835b11b2159447186911d86205407f91e51d82507c0c3454783c63af40f88eb10cfe05fc755820d0a8e1b3407e85311d6a1ea61ad903d1d711b360f18ebd09de07c4758817f1d56071c0428063061649bc8e687a91d6a1b349d98e47000e47123d4c17f1d5607c47588eb703c63af427781c706160214031926f239a19fc13693b51d5d1a460f18ebd09de05fc75581c7061602140f88eb10cfe47e22a3c1e31d7a13bc0f88eb10cfe05fc75581c7010a0c2c1aa91f90a63078c75e817f1d5604440118027041a03b407f80eb1d8213dc2798ec311c23afa0f8c1e31d7a05fc75581110046009c016820d03e214c407680ff01fa3b0475a82e325e24bb4987825f09e63b1c76183551d7e3b1433988e08a6305ec0f8853102fe3aac0e3808503c63af418585471d8e3adc13593588bdb18b430d4547810a05fc75581c70616018c0bd81f10a621f6c8a58111005a0bc412f835502c114c60f18ebd02fe3aac0118027005a083426e84ef09da13847638ec31d820bc4987825f01d60cbc085812f1c8e152c2a3836f2b39096e3c1959c83e305ec0bf81e303e217b4760817b04b60bbc298817f1d56071c04281e31d7a018c18581110046009c10684f901d64d8c08587bd23e622e427693990f063b0a2f6c25d22de3ad40bd825b05de14c4338817f1d56071c04281e31d7a018c18584e1276249bc3ef8ec7106621ec92f82ff22763b0a298c1e302fe17e40f843d582fe3aac0428063074e0f5212dc17b03c63af40bf8eab0046009c10681f105e217e412d84dd09c203ac7609363021a042c3de8eb523e63ef41aa82fa84b705fc0f1817b03e20bc42fc867102fe3aac0e3808503c63af41858eb704d61eb472341f1ac9223243498713025d078e0bf8eab00c60c2c6f081e30a6219c42f681f11d621a3c76387a91d5a02140e388ab24de20cc456825b1d7245bc75a92db079a1b2a12dc17f1d56018c2f68de10a6207c475887a91d5a071c18580850d1e3b1c12d86910ce2078c1aa8023004e083442d48ab8a6207c4758825b0046009c10680ed01fe03ac27a8ec090b70fa41f9876d29561b2c280885b01d603b43ef47a9825604b434441f182fe3aac0e0817f1d56078c1ad8eb9061614c433885ed10620d541068eb703e21ea475a41f1861603f42f685310ce23a8c759817f1d56078c1ad8eb906aa07c4455808507ea3a2a455c0fd03e20bfc00693f5105d20c617282eb1d6a3acc07e8ea28fbb42a475845ed9f2e17b405e92bc8bdb01c426e81e306aa05fc75587bd23ce121c76084df09ca138c75f8ec71d861f74758835b0bda3ae475b9081021d17b6298867103c605fc7558023041a0d6c90a8eb925a23aca2c3c17f1d56008c013820d0b0d14c6298907a8b0f41bc0868eb925e20d6c7584531805e14c423f85870bd919e63e192bc8b0f03fc0bf8eab039e138c7cb802f0a6211fc2b2816382fe3aac185811102c6161c43a4589861606cc7598087256d14c60f1835502fe3aac01680e909ba140427a850304be3b0c7608ec71d62073c07f848b0a62391a0f1c17f1d56)))) (q (q (ReplayFast.packedGroup 6 0x3b0407580ff0a0613fc75e8ebf25ba21e48e68f6d00763abc1308eb1242a4be21c1c2d3242109c67ce82711d8a0f64763809500d20e0c760810b041a0f5427a80eb1d5e1f7476282cb01fa19d40f9931b206a48fc14d882f1d664acc1758eb887b33b1404a806907063b04085820d07aa13d407580fd05ea0bb41798eb907ee09c48e443d587063b040858ec5012a01a41068ebd07aa0f6476384f901d60bc417682f31d623acc75c9215247e20bc983902887b33af41c18ec11d8a09c42478f5287ab042c762809500d2083433b86731d623b1c178925287071f7476280b9041a0f54755838307b24bcc75e43d9859e138433b8f931112483c91f87e687ab0b3c07e8ec50382122c75e84e11fb50e0e05c8627254a3b0a1c0c4e125f90dfe76385051d86019c07f84dd040208247578eb3059a0714967436f9d6a03f41b7820104123abc7068eb286df13ec75f85011d86140c76380fd0172097c18582fb25450c2e0e781d107010bee030808905a61374a4692b7264200d420e9148851b120c2ba8ebb2d1600f473e8ebe8417082c1bf825e802b479c43893b3002a4ab2135c50901fa160c762425382e605c42b9857f2bb5078e0e29344830b043497641639c8e02f406480cb030a01b40b18eb11d6a3adc0f18eb921020d5440d41e3817a03240368187a5d63ac20c2c17f041a0614173930e82ff0254762416382c60834036817f1d6106167238eb502c6137410680eb030a3ac40c38eb905f60dbc292835507ee032426e820d1bc2188430f81e30aca3ab40b287ef10b244cc75986a914b60dac75b41e389ba08340f18620830f391c0c281871d61078ea1b8ebf09ce15d475e4187841a1e0c0b18f1b07e506160b1820d02ff2354a02835521763ae20b1c2f105e63ac4a028eb8817337840f18ebd030a3ab4095812d017213bc27684e709c23b1c7618ebf1d821a9c38c877d0c5a50da05cc0b904d63b0c14683d502c63ac40f18ebd02fe3aac18581c102cf3f8c0c340b987aa058c75881e31d7a05fc755830b070602e41ec8ec70cfe094c75c82e505d63ad47598e63242a3b0440e887b269a1a0c75f861d1d7502e607483d502c63ac41358ec303c63af40bf8eab022202e407f80fd1d823ad42c382e705c2059c7638eb30fde19fc85143d987aa058c758817f1d560c2c08882f305da3ae475981cd06b64c121c1c3d502c63ac41358ec3030a3ab40bf8eab061604442dd8ebf01120e0c1ec8ec705e63ae40e692e687b30614756826b1d8616ec75f85a507aa058c75881e31d7a19fc9ad438381d20f541358ec302fe3aac08880b901fe03f47608eb50b0e059c3f4887f07050f560b18eb104d63b0c0f18ebd041a15941ea80ff01fa0a347608eb501d218b42c382e705c2186c7638eb30cfe4e1c9f5838287ab05fc75581c102c63ac40f18ebd08e23ae41ea82e505d60bcc75a8eb31d8e021c0fc93b887ab15941ea882507b23b1a1eac1631d620f541aa84711d72078c75e8fe302c63ac40c28ead02fe3aac031830b005a3a8c8e58eb303e6385c9498eaf26720a641fa91c71d690f560f18ebd0aca058c1ea8eb088e3078c75e817f1d5615940b18eb106b60f561ea8ec7104a3f8c185816323f23ac21eac3d502c63ac40f18ebd061619fc8fc83d983c63af40b18eb10cfe1afc1358ec3030a3ab40118027041a021c044894d1d663afc27e85bb01d6567435694a487ab058c758826b1d86061475681e31d7a083407483d5010e02247598ebf05da16ec76386230d5a19fca52894c87ab058c758817f1d56018c1859211247e0f5476382ed223a3aca1eac1e31d7a0c2c33f825082c709ac761816305d23acc043830b05c63ad407e817f1d56018c1778eb9039a1f7c44183831172200c0748111041a0fdc43a81cd0aca425c30d4383830a3ab40f18ebd0b4a16eca338ebe82c709ac76181851d5a04b4095817f1d560c2c088802d1bc20a341c181631d8e1a1c412825f06aa070491c416382c60f5472381e31d7a45bc6da438382c609ac761828d030a3ab4096812b02fe3aac1858111005a37841c18e4703820f547638687104a097c1aa91f687ab078c6e48ebc8707078c75e817f1d5615940b1826b1d860a341858111005a0f540e0838287ab09ac76181851d5a00bc106808900063afc03a84fd0b7612c43e3861b09662234312850c8707018c8fb87df256e0d5443d800904be19c4469416384d63b0c14681851d5a05fc75580630616008c013820d1d8213dc07581c10216391c0b185650c5a186c2dd8ebf011222e43de9362851b008c013820d01da03fc07584f71d8109ae1468eb104d603f47d2426b830a3ab42ee826b07060d54016828d1d620bbc12f8de1025a04ac34383d51d66021c338817f1d56073c0f18ebd00c60c2c3ef887b24bd0f569498ff50f2a29ca1c1c28d1d6209ac177817f1d56073c0f18ebd0ad60614756812d02560c2c088802d1bc2205c3f8887b07aa48e40438089001e3acc75f84710ce2097c35683830e310f560f18ebd0bf20f62135c28d1d62078c75e8023004e083413583d501da03fc07e8ec11d6a4bb417183d99d8e4ae429843d59d720f540f18ebd022205fc755826b102e1fc443d91fd051a3ac40e7856b030a3ab40958063061600b491c9015001e3acc23882e90ce2209412f8ec70716474c3a2876f1499) (q (ReplayFast.packedGroup 6 0x2c0048eab000a02fc75990e3261102fe05f8eb9006a3ac40048eab04e2391c00280ed0172083410480771d5a4c648a240bf800a043476080351d62002475582711c8e002c06580c701da4c6403a87bd263e4f7a03bd3411c2e44b42e7845e806b3adc00582db1d720b74763800501a2404476082cf1d6a09c472380ed006a3abc95d87c7111a01dc84092ee80ef002c76280091d5609c4723800501da00d475792bb0f7a479c8f982db1d72032c06380d71bc20d541b9836902ca093c45d85650ce23d1a01ac00b059e09b475a401580160b4475c82cd1d660b4c76382cf1d623c6c40f400b84e200d4002810f001600547c1403580ee002c06480091d56001407680d504e2391c106810d10aa3b0476384e3006a3b0c7588eb721024b1a03bc00b01920024755800501da09c4723835500ee206c7584077802a3af483d8035802a3af41388e4709c613947618ec70d1e0a3200ac0091d5609c427084ef09da3b040b18ec68017002c00a8eb1006a001405c820d010e02240428eb31d7e3ab410493411c2e44b42da845e802b001407680771d6a00541fa87c102cd005600580091d5602fc00a4167800a03b41389350817f0024755800501da09c47238087010a02fc7598ead282e206a03bc00b00123aac00280ed04e2391c0e0881b1d6e0d541ff8035010e0214748403580123aac00ac005038203b41388e4700c242e2005c0091d56001407682711c8e3ae40e681871f4a001407682711c8e01840048eab1d72073400a9211247e22e43de800b1d620d6c3bf400b801600247558eb9039a09c47238061000a03b400a88b90f7a059c75d8077006a00ec7578201000a035406880cf04e2391c05c825f0ce200ccb03841d1d7e458475e407780123aac75c81cd04e2391c030800501da005445c87bd00ed059e1388e47007a01da00aceb904e2391c0428ead000602e4106901d1d39002e75c801500163ac203bc2711c8e00140768074801701dc005800306aa002475581cd000a03b41388e4726c201d203bc35500123aac0e6800501da09c47238061117248443de880323fa059c03b96ed1d75059e0048eab039a00141388e4701720834760810d1d6a3ef41fb8ead203a39ba03bc0091d5607341388e47000a03b406880cf0172378475b836b06ee01dc757803b256d01de1008420802b00247558eb9039a0014076827125d6391a004c0090a520014004810d1d8207c42b2857d0af23af476184e1038a01dc16d8eb706f63ae2004c1f1002a3ad40048eb103e2159460282cf09da071403bc00501da059a004c0b9041a3dfc0b8400580123af400280770a0205e4761407780123af400280771d56073475c817f041a071c756808d00de073c7619045039507c605c820d02e500562be8ebc800b095c759808f02fe002475e806f002a001475882cf04e2391c07e8061041a07c490880891d7e13ec07582ed1d8e09ac338822684d7001475894351299095e0bf8015000a3ac416782711c8e03f40308087242207c61388e4703e23b0491d96ed1d7600242418ebc83e300247c1417f80123af40bf8ec309c641ea0bfc0091d7a15d483d82711c8e03240048ebd002a001475884df1d7e09acb45407780123af405c820d25e5002605c820d00ee0324004407784e2391c00a80fd000a3ac4167817e801301dcb82807700d607c427380091d7d07c600a800503e23ac2004c2571d8208348ff8015000a3ac416782711c8e03f4a2c8ec71d8a0bb433b8eb3242a20748f3887b0f7a11b40048f6080ef095c7608015000a3ac416782711c8e03f475580770ce20ba476387b109da058e0b18ec285d309c47238015000a3ac416780fd28b101de00a80051d620b3c1388e4701fa01841748ec70cfe13bc4a6807685d3095c7608015000a3ac416782711c8e3b1433b91611d7e1aac759921523ce1ef47b2848d1d75095e00a80051d620b3c1388e4701fa13840bfcfe30f61001600282e91d66005407e8dc11c1a3aba002c06d041a001476091ff1d7e05fc12b8ebc82ff0014760806d041a13d40bf4257800a3b04036820d04ae3b0c27b817f82fe03aa12bc0051d8201b4762801504e2391c106809501d613e4763867305a645840bcc3d91d6d0016036801505ea09c4723820d1d8a0254075817906de3af46328ec706fe141427f825f1d863afc1aa830b201615ac8498a49000a21ec3e38fa282f309c47238ec5002a03f405c820d07e63af4347850109f611f47638ec31d7e097412b817907aa0bea1f9c01518ca1b7c76343d99fd60f560e78eaa802b3ad47628529002a025410686750cee3b1c75e82e725b100561388e4707aa01ac036806f1d5603dc7588ebd07b20fcc4ed835b1d723adc1368eaf03e600ec03a87bd10e2479c00a931b1d8e032c840925f1d850fce1ea82711c8e01b475880f706aa0fcc757826d1d6d0f661388e4707aa01bc0368eb100d603dca2683d906aa1d241c6826d1d5e0fce127803b10410f6675b83d507b201bc036869701c2083484083ff28be0fc21ecc2711c8e01b4758806b01ee3aac75c81cd25d50f5629483d51d8e09c4723820d05ba0f6497a8eb30d9248548f387bd07e63af427787b087e709c47238f8100e90f6616e82711c8e13741ec87b11d7a16140fc8eb3267207cc75743d984e21b221eac09504e2391c106818505ce) (ReplayFast.packedGroup 6 0x29e419cc84b10be2144481884d108620e48c4915f295e0ce41fc960305ba39424ddc31b0b4a1594566881f0bba071490d817b1376213442888391086240c19c9189295e13c42fb4c9987722aa41da83b9077a16441af8eb119322afa758c3b91d62165c55e4eb187722adc1dc83bd185e347e0f28a76985f0ed41dc8c2f1559326639883d10ed246dc3aa85dd11ce486c4259684985f0ed41dc83bd0b220d7c2a18769185e25c41da87630b325bc46964c2f985e2dbca6c8c9c985f1cac3aa925b11ce23944ed884b224e0f4492c8eb923150d7e3b48ebd15ae0d7c6178b5b03ca310a617c1531d9e4d541f580d11ebd0d7e1f58597074a0d7c6178c8f19323b3ca4d435f9556054c18c8ecf1e7e3d7c1af83cd1d62347a767ca7b02722b6a40fc3c3063e207ca3146838e861e240ea86829d8f2e8469681e51af50b6e16d82d7207d25c690289709d8b06cc12f82f1139d3b0e1b483ea9d831a9c2df4ebf878e46da68bc5430c1a511c3a18789298634560ea8ea092e316441de83b90ec6166435c8d1722e63adc68a8b3912e22ae275ec5791d4a486a75dcd9329b22f02743ce871d9d3ae60bd91149d6f1b4418e4eb5878e5a4268bcc451a022e24a6c8d168fdb5a741d58dab0fda4852759c127217d3ac676d8c488d9b1b342e24eaf82560652756c3d124cd3aae1e8918a9b6b06fc6da4e5d837e3972751c1dd20193a76397950a9cdf0704737435994da0d62723ce47108d3a462738eee87fb0ff494445898f3e1622747c4e11e213a2e3c890229d070e64b6d4e7f8c965b4a73ec0d92b8939d601b96b69b8f1d3c6e34e638b9641d230ac7430c2939660419698832f074c0cb44cf820e133a724c3bb2bc11dde9ee8776865f0cbcaf64dbd8a0a36f2723d3852b09382639095f49b8f1c946e34de98b9a554a6f0c79729ed17de2fb96029b9337a413e42578b76095a6e0c057232136d607897069b57071cb574d9d8406385a6cdc70f2895365e31485ab0a12125c7294d1d90860d8a66ec79f062a5b92668c6d7289d330630893aa98cb0ef49054c1b8d7e14249f44c058ba6596a5dfc52f272616b4594c1312b012b0eb1782c894b707540c94a5385e209f21d9c71f0765292e3ce85d320b1290e1da879f201d28fe0e2942c93b734f409c8b9691e7184c47985c30b7e0754387878c93a703ac30886e311d623ce3b0887691d739642e148e3ab6612b407588e18c1e39a246cc6dd1eb5235e093833091a7148c2d148cf8c8a483245ec4a9287e152c0a8805900a2136245dc087249122be12282f504ed22ae81f83a7208d220e177825e90f31774319486f82fa5a72434c19b2725216e1e0969c90b30c7c46d48558c1a150c881433591220cd446d483189c2143a412c043087621bc04c482182f21c4ca5b481f9cea23f441b884b24da4aacb0f481ba736464a1ffc06707fd205e1e39266902b1e7c06347dd9c9e1ad23e0c25d0d1a1a1c8de83308c9f141417987830f8207743ee8815076e205c04692330c9d205e3e08815076e06ec3e093f122d1205617981dd26251fc627088d68fcf07040f547ddad520fba3e0c5cf0baa51222cec6650b391ece2bc969a865b1c54197832d2ac10e6e3cb839a8f6314f4254943f0ac5059e32281790cde136402982b502cd1eb61f08e6520c51ea6226866e8eff1a7c393922c8efb46943bcc8fd109622848d846cd831e06540eb85be8d93007c0168150868f0d1c96a46918da2513a341d3110f1119b69aa8174850f03f41fb83a7050d18ee332807927b210fa2fec4f3096117ee27492de8bf33e8c27093d68247048ca594589876a59da2c3c11f032116161cb919c8b071d8418886f8845f152c2a4822e8a8f1c84aee87188a631b44294c7430f221e1a281cc91193d13e6adf8cdc898f1af435c8c1c88fb35d435e8c2088e313fc9d3446d80620a5c1769432884312a473043ffae2613bc3d943f38c32077442343d9a11e19b21eac79d22610ece3ce921e871f406c02d8f8c846708cca584383ad7e589489c93ba86ff1e4418196e886f7598ca90908f08aa55621bbd4e9230a52ba1b9c79f061a1be21b7c6d510d10c2e1d98fa900ae3f3217dc30b06de1c9c6d5884706de1c9c6d582fb0e56332ca9d8da90e560dbc665830b07ce0f9452987291b2e24f417d87230d761ae460d8d710f221854187917d03e90dbe18582fb0c0a1ca43958cc10e461e4c3c387850c12290c51f860707ca560c075436b877a06d2185c2fb0e4a1c9c6db872b19a21ca46ce847b04ba1a5a17dc7270e4a1b443678db685d30ee411896c0851b024403682f129c509c628d913c84d7366c2f38daa84af075cabc424f83ae44b2113c7212cbd08361dd905683e312bc35741cfad92496414481cba4fa060a0c3d193079a23c468d88650d7e53b41fc417f83ba18820bcc4a90d69059e056810722cd059611a93ec82c703f41c140d1958639fc1e683d115ad031e1db8408817f1d84b1040b981fe0e3a01ac3b31f99005602a960680171324059400989964d7a002c00b006a3ac40028eb905a23e92002c0351d6245bc0028355006a3ac41388e4700163ad416982cd002a3b1c7598ebd1d8a06cc815868d27763afa002c0351d62002475582711c8e002c00280ed0172083405f8eb5059a0b447598eb904124af403b87bd243a3ab205fc0351d62))) (q (ReplayFast.packedGroup 6 0x3b3e2998d329d8f3b1c30d46e78f261b9a2a4c54b0a9200ca763c6230f261e1a760c4e50a213ae607384b09d2f06fc0e08f769b77194c14986b0880f0ee42034d7f9d1e3dc474b4d4b811e514a68fc08522b12dfe07c92291ec913e65bf84f91715320e64185ef18dd32e6a918dba994b1c7c8a14c2fa24644a4a574c2780d20134b6f404f809e1172604c2eb2df524c64988004974b2e940d84bb7a29a36aa5d4c03900f12e969db81969733021c166921097073c4401e96ee941f021c0418f0494171be426b81050ef927363c889cc92e30e5495049678e221c5434a477d89ae50c426946838d0635fc35e8c268d071aec6044643adaa186a2d7c4ff27490c763a28e8a83470ef40d18599151616540d18599063a2cca2d6c6b92de235d218ec1e50639169e39685e30ee9155e35c8d74863b0c741da81a30aae16646a445578346169c1da85570b2234ea2d3c557076a164c5764557876a0ef43be8557112e20f453e926d15ad155e53e9392897705f42ff43cf85020eba1d6cc5116ba05f461e419383ae064a142c1e51665068e2c881a283ef25e435c896683470a140d181e503ee1df40d18285077a526c4b88763075a48145d343ada4da20f447886b929b607945d48b8317310a163be897103ee0c741de83b5050a49b4a4d8835107a48d447885911a662e3c69b817d29b6404c65c8d3885f7329435c8c9a850b0c741da83bd03461df44b881f70ec61644a4d926d106a48d444f831b1a662e3c142817d0e96169a142d26d1076225418d9393050a32720d1c77d12e20c6c0fb8595063a0ef41da8299176e0bec6a28b95141616440be8d350a5e12ec651926d106a20ec44f9235100222547fe85ad075a068c2ab84e903a20f3c0788f5689770ed418e85951a8a164469a852f12e2283c49e877d03ee190c6a68727063649b441a87af0c6e51d217dc77d12e20c6c0fb831d097616bc0be82fa8b5f1df40fb897124da20ec44a8bb70b2a0c741de8bb30b222e942978557086251da25dc77d03ee25c49368835246a227c18d8595077a1d8c1d685ff1d6a0f042d784bb16ee2ef42c8874b0f122e942ee918c8b5f1df40fb897106360c7417dc2fb1db512ee3be81f712e249b441a923506360eb41e08eb51076200444f8bb70b2a1d8c0d185910d0612ec7fe85af185e3642341c77d03ee25c49368835246a0c6c1d683c11d6a227c2ca83bd0ec616444678d5f0d0614bc3a1955a976f1df44b8831b03ee165418e83bd076a1d8c5db8d4b177236a40be926d106a227c91a83ad0bfe3ad41e08cd31b761d2c3c485dd0b5a14bc2c88d8a976f1ae43be897103ee16543b1926d107a23c4a6d8bb72de235e25dbc77d03ee25c49368835246a1ae42ca831d077a1d8c5db8d1f02fa2e0c6b84d1f9972404a5dbcb9b17071b3ca7b49718b2216540fb877d12e2526c67f49718efa07dc2c88971077a526c0f28b8292e316443be81f7076a25c257eccdf0d7233a253bc6fd279125d656c896f8d722b8a3bec77d0b2a0ee41da8ab703ca2ab23bec3b9077a29da31ac591156107de1dc83bd0b2a07dc55b83b51a3e2ab22f8d2051571169eb4883b1078217c42d385ae8be3125c14082aa8b4f17742f187891a7907de0fb83bd076a29f42c883b515da07de0fb8591027248143b1914f0d725bc457e41f7877a1644540877d06360ef42d3852f03ee2a24393875511ce224446d94250c6e18e42188669150d169e18e83bd150507de0fb847b275107de3be831b0b2a0c741de829912de2edc4ba8bbd078e1c9475f91930be2206c31a81bf11ce23c442585a710ca0eac0fb9285059a03f445d46438ece19244c886432b9d2ede1de877d063a16544b78c55077a16541da959092df0c6c4b7897317662edc1e38ebf232617a431a81e103ce239c47881150306212c43291ed07565b3c9424c558bc63afa3bec59107720ef462a42d58bc61df2144c2d503f20a222f0c3c3063e448c9bb88e711e207140898ed5109621948fe911f2d3a0fe44038087059a066c95580fd283217840f54eb189fe12c274dd4c707dd394617983ee9a2f0a04b714d0385221aca65cc2812c491df60be877c993331245c581391a052dfe5bf84f989f22e5c1e88b6e98ab3b3c5554c2f8bba4d924b8d49b19c1207e58a8a8b02722af2405cc3d24b230c22ffc3c32d3913e61e383c316f90ce6893933e863b166427c83390bfe17741de831d0b2225c41dc83b5103e3b1c575880b1743079467b480b90163afc34149bb8952504240fcb81171a2d7c5d18ba106361c9475f8edb19e204e45c0480b987e3afc6334683974653646b34635a8fa3ad219cc3390a860ef43b4921b1d4a476424397028bef31fc5b381e518a913e63b196f086bf147c37c431d8a861da43b387630c1a0c747608d1686730ed43b48763067218343419446867316441de83b9076a0d7c6178c9906720f0c1e38b7d1a0e04e4a4d859909f10ce614c83b507720ef44b8859106be326418d8c2f07d61da475e85a50aca1d8c40f86252c523a6c2ff85970c6a05ec1d281532d223e848638f5f109a39b40e085f7101623a405e8f1323260ce42648cb8903f0ed41de9591193230bc1da83b9077a16441af85430b4a15943b489bb03ca079c0f08e512d2205ec2e085dd103e29e2728c299076a0ee41de859106be326418d8c2f0aca) (q (ReplayFast.packedGroup 6 0x77417592d68a4300641de8791226e0c249c4897f0e0e1c143688e8b21aa0a4437b85210f0904f624b813c8937126c2c2452590b2196ca12428b80321e44145852529590e461758a2307225a82037ce6100de1f9222dc9cd08b61bc22d5c0190da21e4437889cd270221dc357906f0e1a3a2a2a6c3091399116e00c8745274641bc3c243f1805a15321cfd3a9227223621c8c70f2bfe3d4c6fe435b8c961b7435b432188b64c8c2b1429f803215248658032839b172430087130e1a16fc353815c831f0064727415d8c024b12071c4ad13a501be328925c80db1b448e740258032051caef4019803200941d181cc80d3104421d402580320c44036806904fa2544037802501c6148c01240e38a12038c49e801907321e7cac6815d0bba4ff4a8489a482bb18a445a88e90eaa1cac48d4025804a01be00c806d00d20e7c13e40259226009400c806f0732246a037c06d00d209f2012c02500da01a40ae402580de0094534406f80de01b4034849504f2113411a8a250d7a266a012c18f0caa00640378069004a12541ad8373271d0736b3d8018831f00641cf967a81c30c8446d40df8e3e5962035c5c92225017e2e591e08033247c00c891300d624cc02f892f0a5a17d42f0894b0e4e1d54473883724ca0c6c10a88db0c72406c4a2401980d624cc02f892f0a5a073400c85f5124a17844a587270eaa239441f88e71096038406f806f00d20ccc1ca891b123e0fa4b3883c310b217fc33e87e31d29017e0e68131003217d449285e112961c9c3aa88e71096017c4ef85d907760e540da818f1235073600c85f5124a17844a587270eaa239c425805f053e0eec1ca891b072224bc2ec814b03990e4603589330bea17844a587270f6d0a7e2fa89df1226526c497406b8bea1644497829f2d0201aca4d8912853f006449285f50bc2252c393891f0eaa23c443288e710961d3c1d2891b0786447c1fc8281053e0bd4b7f890c80d7165449e8591125e24942fa85e112961c9c48f875511de22dc47388a1112220dc037806d00d65a043a58913278604ec1f883c1078e0e444ab87172d06476449b85dd0a5e509431485ab0cce396a1f8c215124a17d42f0894b0e4e1d54478886507e20fe244cc119113123562708468913316940c1462d8a46595a2fac9510bea006202fc92500be16544b4893c80bf241c3168019124a226449e85a112a224cc497912511ce212c448919f1fda0e5448d819b00bd226600c862501c60e842d1462d920e24942cd81e51279178600c85e112a217d61d08f768bc34e14036806f0d2e1afc49285e1078259b42fa8c2f135117d64e189248bc301b403786970d7e346c4ab456f8786589c88f452b877a0b0220bc3bd24110fc617a835b80da01a413c40238f2655a200cc019125e166c00c892f0b2224f400c892f137e2544492893301c6449419988e707e2212c48d80230bb2052c1dd81cd836a063e0bd805f8bfe247a011c93d12d2249200cc9bf12a20064492806d00d607344898417127a037c036806b00d2008c2ca8933224a239c478884b1122219402f8907123e063c1fc919f0336397c2ff8fc911aa3de202fc93d0b2a24cc89288e5224e239c4508891120a01b4035805f033217541dd852b1f06255c8d28d1b06b617d42f980f710220b742b7452b8baa17748db89570c022efc49b441787820e1c9e5891a87e301ac0368387078259f46cd89131c124efc49987451ffe255a0e6c1cd2cfa01ac0368d9b0c4a00642a789bf122638242d141cd839a24940f281e703c224cc483891b0e56448c47388e51122449c41f83f1123e178429543f19236249407080df00de01a42aa93930e0224dcb41895707e2518ca5785e9079a457c74482dd0fb243020e6c5650c4a153c4df85a2803326fc4928f97039a0ccc00c893d0a9e01bc036806b12a2038c7f684170bba14ac392872b0e4e255c48d894b070e59f43c1869c8a57458c3aa88e711ca23bc44888a1224e22dc7ce89572d0624dc2979425086212f46cb892a882f01bc0358f810b1a4ff448d852b0a861cac18c94c9224624dc10a88e72372236c218865b13d1073609a813b027218942ca8951126614b40e6835b01ee105a2b7d67f1f15105e03a87c3079320240e281ea86b701bc03580691cae15ac74641cda24a23c443288e511321ca4482862500da01a42b6856f039a0fe40e080fd03d6201c401923b23fa01d446e8e71299246a420b9356839b2414312806d00d601a402f83c1039a0d6c1c38e712cfe246c31683c9209e03dc27088109f3b01b403591b728c60f047ce435b80da01ac1e0835b1f3b0e1c48d4f97937e526c4a849df8b22166c07149c39386277a7c1c7212cb53e06037806d00d6366c8ec47b78eaa1edc8cf4f7f82960eecb61871706993dde2cc85a101c526fe41685a10b3226fc49e4f71a7aa1c4c8814f6d8d5e1ad4176c2ed26b936e66dc86b91af53d8635c8cf49ccb115c2eb940a8f5b0f9c73243e18f5a0f842944f5b83ba29cc1f54c838ebe1bc2636cc6d190631d27abc79f0de5003eb0b800f23a93b9e04180891dcd3d4e2db84fd2bfd3d1e0be92709e7f03641f746cb89ca0b4c3654f1b81fe4bfa3f4c7e910d610f204dc4df096e143493c809a9e1f44842b14f05a5ee519a777d5672c95232623a88c89db73b6c7d884e91f693b6e27684e71f75) (ReplayFast.packedGroup 6 0x3d244ab50cb8896544a860c0591fc12fae8ae8bea8a83016422e453f8e2e150429f892f069d42fe76590c89e7f036c79f47eb864e1d241ca825d071a1c840b687eb125d42ee8bb83b0a1733a5449783529d9f3b3c69842bb85764a42856c31f076142a6753932ca1471ca43958cc4a12f1144a3b491b92361e12849c4510cdd423e249827ca10b0fac0ef50818d3e2fba83dd4bd197141d630b92e8a0df1ae465d4ceb891254ca5f7cbef19d5368634f8b1c8a531e44b6c89510a51116e393845a84d709ac2f18da088ab1c54194832b08aa19a27abc1231ead41ae0918cd90d3e336a405c3ad10153d5e66a869f19a51dee28e85910bae112c3bd9326901f0c4413f827d101e0bc47ab415982b20d32832c14b07763dfc1a6906388a6111449b4a238c0626fa012ca23046e08a40124cc791c2150cad5952c94470eec1ab8353028e24da012c3bb004a24dc1a6494b8652288a23cc4790c3509064a5866b0e2a090222dc7290e56331a22bc45708b530a661482c08a771c7c29d50578d7e3e02822c7250ee540f6ad5823a86bf1e741af5035a24623c44328c2f09e25684815c1c5244540a628c86f8a03b445c15287848557273c15590118dc612c2732d5b702a1394605184d68377014c02b81ba8f5b1e443d6861507ca1b6ea8280ea87cb0f9436d967288b71764732866f02863942200c5d50f4245b21fdc2392d8108ee11d822b00650cb61fd84008247048c986812308b64b841898523271602541bd832d0f3a166c80d836f04da09840b48d9b070e07540ee812f1476054a7bcc3bf07653946b20871d012a19a4389870d1ef1116e22d90fb0245116e3a785a3024602541bd802f003a548438e864508b5393669086bd17e537a62468f8c9b03445c3784a89951207945984b5596aa1af45cf4d6183aa3942614d4e1058918866f4862088b724cc4e9412388b6048a3c4c74507ce18243c44aa398521af46c041239546048ca8a8d611c992e765ce86bd16a535867cb86bf20222cea607cc0f0d7a3582808ca4f0f752a8e09195151eee1a7c551421384260062787c51d0bae4c9c22596f10ef75a2ca9784da8247048c22dc791012a1b4422d41239e1e2cbc7878b3b02463c3c3bd81e5150e40745128ab88ef73c3c80841238e9e168c7878b2f1e1e2cec04a9011203a408c55c8395064e25c41ab814704521dec09186511c11408e0f28a86a03b2b8c8c988f110ca239c42583c710364a143d381e71c1940467f68af4a01f1ae45834f0f8d3e3ddc59f869f1eee3c3c55d82e915453c3e34f8f0f15c9403635c8d8497f71aec5fd500b8d7630aa7fac5c90ed53fb6188879f1fda1be2551c6bb15453fb67f680951f8d3fb61cc831108053fae3a788d2997332e46d448e18a8623827f1c48d0ac5171629e85cb0d9a047c2e24fb19f620e327edc0d32ad93f3636786f09f8f0f741ed85189f7f0f9c1f285189f7b166c2b185910b9618627ddc71f0a7a1c6228cc5190a4e03aa7dad1ef11f93ec6193837102e604741a64fa592361bc274ac14d1d293e8e3108f9d83ae17127cbc79d20c93e4639285e322c53e0e3b086f29f030bd43794f7b8d7629827bcc9c30ac53dde3a4825d22e93c5618d821524d53c3e331881a832b047c0ca4eef8bde4d2274ac14500653a36932928f25090cbe19795fc8c9b15143264e5f823e054272dc3192a61395e16992229c9f0bd4ad0477987a259542f1817d0ef12efe2f183192caa23e45df88fc9c930f047c8486990d24dca292c52f0a49365e1888d969bfb02ac2ed81b6949f177452545d18ba2293a68bcd170f4d365e3d080c68fdb0f4418f87250eaa4de447388e5109620fc32c87ed2aa91b862e982268dbf1b7c37080ea8f6f517c6cb884680df0bac0374643862a45f21f9d45f07e6190a303c6070f6d0e467458785072201ba6e0c5332a0d14ee29d864c9b2f0774aa083e89aab355425b84b51e29355686684bf1e31352e0989282977f20dc331833694d307642c64a25829625c20dac1d50369288e364835087c318541f040b3820a02ca4f4c2150612105a00cc0191e1d277e00c8d4a8a9300642a449d380323bba4e1c0191b81238e00c88e2937f006498047dd80321f721ecc01907b10cb600c832c845f006411741238032048a326c0190c99151e00c854686df00641b743e180320f824d4c01923fd005600c8014934b00647bd4185803206120fac01903e9266e00c908e92d30064a7a495780325aaa4a8c01920c50dee00c837a9297006472449458032581a49ec0192c3924de00c95dc926700646aa451580321452497c0192b15115600c84549257006497a492580324b42187c019061d1dee00c877a923f0064822491b803241ba075c01901d500ce00c803292270064890490d8e1a1e12479c65129e1108609c841881c700643c886d1270212a421080e3120e23cc148830f22fa274a483c6d1095210849ea8a230e1a0bac74540e3803203a406b80e701c51806368879126621e14387870d0e8a170494987e4839b0c6c2fa415d8da218040ae81cd26621c3c3a287e5252651e2482c371288123661fc828105ea25fa45ac6d129e51ede00c936f0a3e1e44304830f26d11ade388871506523a2c70b87e48beb199c33094948bc350942188d968b0b00649c086d10f221c1438383091d161e143f290d50dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd660ac842b06b2465c388870d248e0d5c11491e0885f344c6a783c319ad0d66215815906b2009422a92470e2e1c5421784912ccd0d66047801b004e033c06c835926da594c2d185cf24a24fec8c2445582b229b42d18545085600c422a842323c11156328842e885710ac3558efe885705640488025083e3dfc390842b06ae4e5422a8031083e168c39d87590931140e2818cc889331b54aba825f0dda423a22ac7210d4e0564048802508564e541ab82392b4611543a3856500621aac20f86d504be2cd43768498966b1254b21826f0d7e0fac5d290811caa2cd4b5e8dc2974b0fac76590f321da43fc79390ab1afd115620f8bfa88571c440ac8091004a107c7bf8021085650dc90e845509264804376827f068a06c222ac42b286e05640488025083e568c22a8599092a590c3678ba50b9e06da5d2cf7f286e177424b86bf036204c485f9081166a300470f88931b652cd668d868288571c440ac8091004a107c7bf842b2439228e39887731a3a23fa281c50307a23244671442b8e220c5c0ac8091004a107c7bf842b004200bc24b86bf2b461634663815b02e2034c0588ba5026216640688b351146346c9bb8ad491472c5459588a316812cd65798b35159a30bc5994c0f9b4a36fa600cc0f0d721aec6004bfb8e7a4e5a5d5cd8f1756079469d42c7858e0b024a5c6cf2715247632891e092171c847fa46db9a0e57041e383cd191d141e13f912104f511de38691e086a71fe434b434d9e8a1b3485c415982b21684a8a834d0472579a1a6d5a302b2148c39083d505c739548fb415982b20b8c1a68711232d0b8e0ac859905c608dc118822906a6568c39081511cbe009c8cb87970e1a1dac8f093e5052e1ac436986db28a242142d9847a88e70fb470f42f1aa9e1a7c3aa88f110ca0fe45fd415985c608e41a982370462568c7338fe102b201fc13784730b46124c37a86f906de1d849b8890a82b3568c1a982e3046208e411b8fe11cce03444a583eb0b4611cc0ac84750bba0bc41a691f912390bc60a8915b05e111d623a828595f20a1454542f188ee09f46e487f901d2591c178851d1f064cec3594477804e0c0c18989bf0a320dbc23b8507092a12944b644738b46036486090851cbe0d3438b8711126e11cc2c650c18b46183c53ac6bb14e93f86b05913f26da2472675ce551ccd252e17182310452589449682970ff24ce4072964719d609f248ec345239a2472213c42709f10b8e1a9834b129643041718fe088f751440ca861921090b8e03e871504fe09ec171825f08f61c4490ed1970b4511ee23d94cd242f1bb424a52099672472635d8aa486a7166c1a949138e265c2448950aba10642ac14e8f26a1033a1c8408e7aa17f0fac85f4eaf831e1b3cae14475a36e56421a9c353047208c4ad18475069a1c5c49d90632852017c757891c88eb0d4c11895a307d616442cf823904520d142ae847500fe122c13291c9012a42fa8e4ce950b8a51440ca8619210a472223ac5910abe15842ae8353068a05142cf822912763a5411b82310e4211d424a86ef04fa1fe43b586e922d147263908e950ca24724ae1491d87d6034448e51ff861253528c2d70906de45a249dcf4512150d4e1a5832906a624ec184938929aa3a54253932692770d4c2af87211276124c8c2493b86a6157c1a58329029a26248ff92090ff209a437a82f1127548261a583290e4209dcb0883a922d147fe1a5832904f609fc3fc83031277589412f47998ba61e6248ec0b51e9a523a485c91d1282256c491890b0ef224ea8fcc08b011a03447a6890aa39b24dc23691cc8aef15dc3a651f795ea2ce459d8187159d478e35c8b02a3c3579435746cd805e172c25786cc95132a2457b51d98d762ce28ead6f31671171625785c4a39b1c548e28936a3974a2c6d951c98dbe1a5a00cc5a3237200628e3d70913a5471625386b4a373124413e51b1aaa21702675c07f0dbe33aa305c4ad0c1537166e286b91b0d36de24884da9b4b09ac6db85df1b4936fe1358dbea353553c3aa447588ea10a4ae151918d7636c253aca9114ea2a4c54f8a9d0ef22a9a326c92d0c96524c3268032a31b3b5c7cc829d1f3d2a165428a8b15063e4454651858dde09fa8bed255185945beabd90e8a2db45b433a867721b145b6825867320a945a635886b30122063a02cc0591cc9458616780f905fe4b0403a515b805e00840a84fe19fc20d4a7d8c3270e923ec289fc34b069a015c89f514982624522860d0c106a5456639d83a10eb945562e790668c0f147c3039402a293112c02f49fb8e8a27ea8a1ceb5033649b289dcc9d2a8a2dbc3a8813911ce224464e919f193d44ce1788786969b325435c8c8c8a4b224429243cb969a0d960f28c0c82b33a840ac415f8796057c1b24ecf833617fa69fc9bf0ded2bb669f8ece94fb29f4576499b8292050c4cd4945a79a2514ae545f9882217e2898c791226912662498dc8844f1e44113424189320902890c2e304bd445611c866ea1c72bd4866c6bb152941963c888229ccf399c5434f5d82463d72773c3b52b593b060808ec083db03fc0f647f181ee1fc2536ca6d20c93ade3c88eb68f131e4c3c44eb3810a3b9a1bec37d1d6522f62e688bc8c7700ec31d407783aa01da838c50520e1238e2a188e28f6317343d8501781fa405a05cc1c5017107b60e281ec92af) (ReplayFast.packedGroup 6 0x58f2370c3270712568c8ab9287071a1b7ea2182748db71b7c358446d8776176cb29846c883b17fc36d911e87970f2c20e839500fa1b4439089350c231b44211870d0fca1abc292c7910da227343789611006217f220ec39500fa4e04ad185cb0c02184c30889bf13990f2e1ca807d0e9e1c8420e83cb0b460e463c886d10e863adc1c844438d722f9a211c7910da20e421e5c41d2b460e5403e91311cce0f2c35d8a928797433448393811c8e108c22d86bb07961aec54887550d76239c2928a9c88471b449c087910c2a41d44df92c8883b0e54138c07d041b1b449c5407da61a0834a8a807c841b568c765807d009e0e84390820d04e20ee41ea91d484e3013c1d09209041b083403e879d04e23bfc3708281083a28a44ba427184e201f47358a4f236d083603e9515041a568c02783a108850836ad18afb2b4601f43ce820d1dfe1b8414087b2841b568c871407dab46034402783a100fa2ccc03e820d1dfe0a04ad184231192344c5148cd69193568c1068eff050201f42118299236e346c8c984f111ce23c4425886507f203f416982fd1056232451483af13aa347a464cc9313de27c481a44239a9e339c651872520065b2203ec04f0742108c1068eff05020c24118807d2b4623248ea80ab03ca2a2a464cd511952356467687312d92214448196550eea1dcc6a485dd0d7e3dc435c8d2c8847083477f8281061208c403e83b9009e0e84ad1842311922464496906f19b124b65148ae892330a648db8d1b232617a447388f1109621941fc81e705a60bf441589752dc20ebc48c8d1e91931ecc6a986b91a5d1ece8c988e710960becb648afc88470a0405584232b2246dc68d85dd0d7e3dc431381e51509108e3d9842319de32ac82083aa8f6746dc68d91930bba178c35f88e71ee2212c67296c9194110be21795491ced1d66367847b8c965572106c20d1cd50d4635c86bb180d0bc62ed82f0841b013c1d0820d24110bc6254897d11c50836ad18ecb06a2013cad182f1041a11ea36dc28102f6208223dc51d2a9e1d54478886508f60fe417a86f50d7e346c20b447baa9e1d5447291270d762ffc5fc8bd7236e346cb2a85dd0d7e3dc45fb4351809e568c1d0851d23ed08361d096250d9e192c3fc955d0a3a259cb23933704190bc6ad18ceb2b46013c1d082f12392399a178d5a306a23b2c28e954f07d6399c3aa88f10d762194ac88d1b236e1afc37a82f505e20fe487f862717f10d46ad196252d7e1b3c325892d29ee1fe425284a92aba1474ac1876312ce591c99b80eb08f60d422a2c6bb152d131e2638d7288eb1ae435d8bf08887110c6a8420d841a168a222d07b26521ae460344438d762ff2211ccef063e32aa11cc5dd0d7e3dc20bbc6bb1825056635c8b0a815b1b6c281942f1cf5026e2228e9480fb0ee4164407b8dda01f424a404fab4605641dc83bb0ed21d8c3ac807b013608e4027851d2592113c2218313015a1df40488937069e12a4497826f02ee168423a41778a3a437c35384a90122110c22783eb07720eec76584750c4a16540bb874d0a8e04b4211447594ea399a138c417167508e611c866b0e2a0d3a027c271013625b40ac83b908ea013c018841f123911d6ad181590776026c03d875907d60ee48fc8475045224bc29fc9a5123911d61a783290a0d09c63ac859f02b21da403d85910e9a568c1dd859b04e2026c390893b20c614fc38c8fe321be1a9c23a85dd1cc655ea138c1590772568c9868eca813701ec3ac815907720eec3b4876304e2026c2cc91970e220d3c2a2849302b21d8c3b483bb07721d64138809b0b3201ec8cb8711069e151424395a3222a16841f58ecb21921ecc13096bd15111ece3798a531b9115163b190df05c701f4aba42718a3a4b2426d8313249e49d4056801f0a0d026e0ac83bb2b460ee488a8ceb0a460b8a03ed68b222e00c421491e080f705641dd807b06921d642a2856100f705641a487592b460fac1dc83bb0e4219bc3d986c9119218942d092e12716148c283952704d2584435f807d0b2a122c1388e5f0e9a3994353807b1d96026c34190c51a365af46aa8d84813743b481390ff1e4e420c02480f52742026a464c15907761ecc36483490cde1d64ad183b90ed2141c927849309b633aa3d9c59b02b20eec0a683b90692051433783430eb2568c39085910f6625142cf8ecb119125163b184930de123262c883eb0aba3abc04a90c88f6724ec13f827b031e06cc35a91692d16485a3acc1590ec60ee436796251f9a1fe4a3945458d92124428341778ed21d8cb0581750f6605dc01781290b82039c82c84b088473d3421144d389a60f441e68cde89a732341e38c9a894f244c2b143598d7a2a920acc159133e0d6224cc6b9167110ae22184a70a36394a211ce891f425a8c789441d958a1ae456744178d762a9a1acc15906b20094b2985db129d0d661ac81592b0600840178031286619443579169095e105c923823106120a44464825f04ed105e05882972c2203947c1912d036d0d660ac8359082e108c2ed9653004a107489a86e909a5108e0ac8423129e0092211c15906b2105c018842925a64784118830904ed105e048842500490d660ac83590bb610ac89a86e909ae394c04580a7004a00c4017842323c208c44a286ed082d11b6012865108ab11b48e2442b82b20d6404884a70049)) (q (ReplayFast.packedGroup 6 0x5be3bd804f82de0eec113801b04ea013c17483fb046509d60b783bb044e1c843c893c10a9a1adc13a835685c73024255416f844e05bc02794f9044e05bc02782e9079508cea7c868282df089c390823305c60ba41189247080e1c54194816f0b224e0c3a1915b184e141a0b7c2e305d20ee411392470e2a08c40b782912b4608cc3a1815c85df0bbc29442e384661c841c8415d8f221b440ae8e8a855733a468781e5171108ce1c682e306560aac0a88051068a0d0c11943458d6e0e32171c38d044e101c35b42ab871a0cac1948717044e0aac1a683b90d6d0aaeabb838d044e0aac1a2834323fe0aac00d838d068a406c34142ab80360e341948711044e101c171868306920aaa1c6d5770036089c923838c84eb108c13a8444844f0ff41ca822684bf097c4419132889317f437844458e1a1f921fec3a10797006c1c6d30d0d050d3e30483e88693112488a42e3852e385c07280e90dca3b1c3c642c7ac1244b40eb878a84c31ac435986510961095657383c315a5006e00d82e9044f01f411386d106123e0a0b7c2c70d6a1ac4010901082bb47ac3c2401ba61a006a0a2c9311ea1006e1e5801b0d9e24a47238f77009d009628e8a0a8037009400d834f02ba0f2c0a2859102af0954130846d0ff209643908237064e08a48e387132b4601ec1a48156828b00940ae83cb028a4a643bd40d981b211520a2c34f004a006c0ae83cb0e9e1c8403d809b86920f542d1407b8a3a08dc1148327254246743b4903921be17b4189826108aa0dbc0b48d9b070e0ff4097402582ba0f2c0b79299003608a41a782371226009412a812300f64b8413e809b069205141a684932a22111204dc49108ed01ee0b783cb02ba0d3c00d802504aa08dc11495a306060c4c137933905c6051406c9169013601ea171d2990b36244c0918327233a11dc3b4848d21be1afc2228f45123212ac1b78169070d05be1e5815d069e006c012816f04ab08dc11483272b461c843a591c7071a0e24328816d1e7e24ba0b7c01b045208dc0b7874f0b46234c3ce82e32715009600d834f004a05741e581230b22095223bd19d0ed2129a12ac7f904c208dc114891325c209548ce87691fc640e212ad5a3028a036423b861922dd009600d8261004a40e41a48721046e0574193822904aa471c328871304b20f2c4c68327125e14640b6812f03aa474a012c721003608dc0ae832704520d3c12a91c70ca21c4c3fc826104b20f2cad18157131a00920abc74b064e44fc8e9963507de163424381570de9095600d82610e9e4b842d141b986de1ac20b7c96d0a7e117200dc15d0796006c0b7859100b30c9c1ab96c122ae1c840dc851d0d921d2c3b4825501221a9c4e980592a3d06e628e90de82df006c0ae96c10ec60c9c1e583571e1e006c0ae96c10ed21d8c19383cb06ae455c1a7816f0a3a4b2413d95271b6d05be3b1816f03721a9c28e82558ed21d8c26b9527259106e63a788d321bd05be36484ad02464784358968b0d7e14746e381310e9e168c36f84310ea2239c4488559149617748df8b16803705741e59157064e095400d814d028a297c4c6818e8037057412a874b2d821d8c19383cb06ae455c1a795a30d92456c25685c50a82179435785250e26096436484ad0dc2474c0b7816d02a2006c0dc836e8dc33a6cb1a81572b791abe35985fd21bd179670491e10d621b4cb6845c5864e0d5c1c692a70dc115063b4854304b212ac75e91d284ab05741e591570a8205340a282550b8a124c13d45c58ff245a4292c4930a4909560ae83cb22ae15040a2814d2b460d3c06c818f064e0d5cb6087690ec6048cb1585c500620954b6e870f12322434357925d0962039c2f28856923312ac42b838703b63a9431945c582ba0f2c8ab8541028a0534ad1834f01b2063cb6087632c560c9c1ab812300660a5c2e29169121b1afc2cd8445919246fc83d86bb0889232670f8aa28a830574b608769064e0f2c1ab9157069e568c364915b095a1504464801d009a09ec12c890d0a4a1ac435985fd0e2612acb1e8ea51fce1702486c76321be445c36f48c9879605748ab832706ae5b041a7874f2b461c840a888c911a604748ad86c90ec624341c683870e1a3a6c75c91e0921b456c2a0876321be37bc36f48c99fd60574b6087690796455c193835702a25b1408e8763069e568c464838703ba3a6a464c15d0796455c193835702a25b043b496c522b60a942a087630dbf125413486f88bdb0244067851d0ef911560c7845500651496376827e895b1fe470b96110dbe0e1a255d4b52c6a170223bc033095e1f720f8d169011e063c0f88032869f05741a5c74507ca1b443c893811d160f9c28c86f082bb057403e86d1126a08a403e8721072212aa13ac37f266d057603e95a327021b441e587210d6e0d3c1ab834b0ed205740a6814522d2063c3fc86af04ea24d429242758da24e040a68145031e1abc8b487912b46171430084ad1d2a184c14a89bf01d61bdc085827482bb1b440ae8935072105768ad86c90da21d3c0ae89350f221b4423b84230dee1c34b0887e482bb05742d144ab8da21e4437888c9126a108c23b870d123a1f94255933701ca17b470b92c288ef108c2fe847691931b443c886f12b0627342d5837f13524ce4309890d0fc91ece3c8925d09624b0c07385e481b3036479f970902e6) (q (ReplayFast.packedGroup 6 0x17921dcc7ab1e35037e21081f70d720ff418380df05162c2a06fc3bf01be0ee2210c6b908420ff4091927311ce212c41b830720362bac557914312e9108635d83fd02460c1c32141f7803211e40fb86b907fa048c183853b08420ba469081e51abd10862108c4a8a771aec0918b8d17362e8c5c08b5f0e8a1e4418d86d11d161d5ca4a87850782239c477821b0bba508442588b70c523a043d3447983ee1ae41fe8123060e1aec93988e7109620dc321864d0842450ca6c8cf08843079463041f78d720ff480d84790d7607dc21086050a750a2e3ce87450f121b449c0828a8c0b048c3ce82e91ace285c304453b936214ec6334421979223245f38c0108421b443028c0283ef07dc5d18b4b0a771d143c487930a751a0e09c833d0cce465223cc3fd024649cc473884b106e1aec35c83070c86545423c464d9a42312ca548cde88f31aec23a84791791190e93988f110ca239c41b8b8d17022d7c94294a724ca03f43d245078f22141a304c7450f1214ee368828b87ca0a2c3c245078e3e59dc2114147828e1f921fec3070a761ae41fe80950d3e141c3048b0b1c8e35e40f28b9e8c1334bc7238d2a8a0f1a7c18380190e9e17b428383cd0c120c6435d8a9706120e54122915f0c23210441b866329d118266308c631ffe1d6462e45078d3e349c69587591a46134c7ff43fd8a761ae400c86bb07fa182428386bb139a0c241a881e5169518261838bf10a9a34ba303ceb700dd17b66598c9b03ca2dc22f2cc4b18c217460f28b5e8b8b30c461a81e516b1141e18385068ab32dc409c8cac8a770c1c29d869f0d7215062a0894b041a36122a0c69f129600646958c63196e54549c58a970d7e08741bb453f80320834643453b860e00641fe86b9041a141e6338cbb1a5e2e8c67d872b06320f0c8f8819b2359134638985c08957091c92b4479a2862f9a1fec3070eda0fac00c874f074a1ae426990c88373039417581b8860f0c14183812308f10c1e80d850709560ff45e0901b0032321446483b5060e3fcc16085891a32370c1408db30636299c0be90ba87fb12ac28389d920360ff46bb84d1203616246b985e32a2e46fc284905e87fb14ec93988e5224e52ec14084ab0b120c443cf901b13b2141c00c8b2f07760ff463b453ba036141c35e8aa08a53006425345078a0e149634f86b91fe62c1a283c50702b1145e1cc92628a0f49cc472912709561ae4268858906221e7c4ec8b0307762c02268d01b1cd512ae25584790732048c00c901b24c60aea255c4790732048c80d84d10032054c25544d18032131e35c8aae88f3406c8e786cf08f239aa256c3112d6912ae8b98f62857737b415d8c00894f1aec35c8bc888f30c1c1da948721520b0223bc6cf2cdd11b63c9965c888b14f436642418ba6181a11ec23d0481101e3cf864287c700643e0439580325b5a18ac019265d0a7e07f8e3e84270e5414f405d8ac6017410943058f2a16ac4e686d1061a0c1418a86f113520f8c3c393310e0a184c30843fda4e6239c42583fb0b120ff45c48e490f4d0ff693988e710962b8c94a901287f70ccc8b991ab1712536468043cb8e3e17421ddd3af29de3e421dcc6bb18150e865e082e919090e5604680910b850e4626386bb2b2d0e361db93c087131ae460086bd17a253645a9437f877a45521adc6bf12c50d5e6378c4f03ca2d821a7c6450d6a16bc4e7434d93b631621a4c71313365b0a1a2cde31ec50d0e1cc8a428653076c3194327993630cc64694a719750c062e7964485d304e415dca4728da1d4213ac6d1139d09c61e087a6846f2e8c35e8b5684631e847fa42299ede1fba0b7c6b90d762f620b6cbe10d7a32d20aec5c90b81055e28a903881371e4436b809a829b034caa541478ca21b443d98e608283447490c828881b3014c15d409b8e8229ccaae87870d26077423c406f8da21e443a1853102ba01bc3c2407d8e560c7c9ba407b81aa0c041758c29058a134437b4059850228a2027cc9f03f6322a012c5332afd006e28d85fc8033006c1ca8327004a097402780190e8e0e24ad18059011e02441ad8f3e80b300941938747072a0974a7e816d0fd6016472385c480b3053429d404f804a006400d8327072a1c848ab8229046e193200dc07d009e009200cc02500320e848ac873b0ec61e3c03e832704ba53f48ce811d2bf9006600c809b0b45006602c8a6d00b2006429e801b04620ee4923898906520d3200dc01b261a482200cc09b00b20094ad1807b00fa0c9c3a4825d29fa0e24afe81d91e7e4a1c016801d023a3ec43b4801880f700943a080590e420364193825d00f5036604d80252b461eda04dc271004a1d24193805904ba1c8403dc64b065d008e3c986dd2dc63b240118291069d0166012839500fa013ead188470f221b5c7ad837f07d1009601294f9004a55dc03e4025813601f41ca82e9004a01ec02c4025809e00941dd95a3013601f4174839512e25b040a381410452036204dc0252262013a03dc04f004a2894898807c804b09d403e802502de0e541748059809e055c02c402582de013c390807b013605bc80d827500fa5b043b4876300f60ba4027801b117a2ce40988025092e1aec8be8c211126304203dc04f04ea01f41ca82e900f6455a0b7c27500fa0ba40b7432b8f221b449c085151a7d09d602782338da224d2113c7910a2d) (ReplayFast.packedGroup 6 0xfb419b84f103ea0fe407e82d3038a383417e94a7105627c44f788b883eb339c6518b951a8a03760be91f0815b51ac3a988e5224e239c42582c301ba02b463e8c4916d612ec61d40ad83ca02b206ecc75085e30d45b2886f188502b627c8b592caa2d8a054c335004605bc06f874f066a008c25496bf2a9e1d4c47388911096051c2e680dd03ee028c28e80a922ce10c40568345057607d447c87132df10d163a780ad068a312462c841d18750d161ab88f91e7a179c63440a38952173406e8543268e4ccc88181d7068a135c051896906de340a1a2c6e91a0614520fbc3350046051c2e680dd03ed0aee1a282bb27e6107464c43459a7a0d348cf8d4283ef0aac25485cd0a3a07da19ac023028e0c1e3ce96f0857b1d4c47288e701be2bb415e913b244e199c32e83348587202c62c42bd9a72541c64e42b7a6de147c3ce85d309520aac0fbd16709ae015405182bd056e1bdc41087dd031a0dba0a3c0230466105c01181470bae037c0fb82c30ea6239c450883711ca1aec183834508964c9c8cc849706b6489c18c865d0f5d0d6e5ef898517b90d161ad8b42860f14f488185dd17aa23e20a3c1f7060e037c0fb82c30ea6239c4508891106e008c32a86bb068a051c1c4835b2d2e0d945f9438996922d445a78b43079a2efa1adcbc703ca2f3a1a2c51d0b9a12a43be80d31d96581447543278bba3dc20fbc7250e5607da161c2c30046037c3ce83bf19490c1e3a988e7106e1aec6098b5717a65a5c5f142c38e9e037c35d83a502a60d1215dcb7d05d232fa155c5cd095245fc38487070b7e3e1c9ea81d70daa0dbc28a8e50804b2d6c5ac8b6316d22d8418f802483ef1aec5f141f582f201bc1498548815302a422784d8833f4ebc1ad898482df12a429e85910896398ca5b81d70c41051e5a28bdf17b621a45ee40dfab1a008a037d3d522061afca064023803201ac10a86b900de131c01194c90bd901be26386b900de131c06f872b1cb601aa06fc4c70d7201ac7f98215196e1c9c06f922c80471ae401181470d3e15020a3c023098e1ae4037c06b0d3e0854a648ff3196d008e35c806f098e01ac10a922702de051c65b962500460a04193414780d608543bf80df86363232037cff3098e1ae40358215244e01ac10a8cb702de536c1e588e70ab21a6a035c0592036037c58240598032406c06f806b00b201bc183812315ea067c0fa81f705560aec39491bb0ea6239c42583fd08422cec3a2830707ca0b0c74581470782442a15dc0df203607946cf42aba0360c1c06f806b00b2048c0378af5033e0e241df8507119107de0918bb917622f043a286d10f223a2c3c283c10bba17920fac0df20360fec5b3419fa4e62394893819f055631141e38604833f2ee45d88817171101be02c819f00d61af406f8307203601bc0fb8f7880df048c06f901b00de0a2c1d0419f8e4a0164091875300d6067c06f901b057607d42fb853b157117de80d897483eb239489388e710962d9c5d88b891d6a3bbc9a4817b10f22ed202cc019033e1af403580592036037c85185f70eaa239c41b884b03ea0fec8c08ecf084118166388fff18fd17de8518bb916f22ec45c4912514520f0c47288f103ce20fc432967124ee0fe2210c1e51a1d0fee0f28c7e83eb0794669405980b2067c03581f520360c1c7bc80df0a9a2cea0fad01b01be07d41fd84208a77239c41b884b228511e647288f1224e21943b9905707f11086662912511ce212c41b8c372286325202cc3072036037c0cf806b21460aec2fb875511ce2394893805929b20ff60f28d8a80b3428c5dc8b7917622e9ca9483190a5a2f0446d86d10c6e2e2402c86b087f7428c74287551a361e7447886bf0de6219472743a18742364a15dc06b0d7a5454037c0df20362e746008bd12376305a035c019033e01ac03782bb27021eb215dc19f07f6406c06f806b00de0aec59d812301be406c18392730557239c41b884b22860aaa15dc12301be406c4bc8b9d03461eb415d406f80de079406f901b165d01be06f901b16f2448c478886511ce212c5bc8b9d034601ba1fdc0df060e406c2fb806b8b1e01aa1cfc1a307650aee5c48bc1078e1c94a5394dd234d07d606f901b2a2a2e72037d6e1171101ae06f901b060e399c80d80df060e45cc0a9874f00de048c1d28de7033e1af455081a300d501be80d80df060e399c037901b01be1af40fa8ab907f607de1458b3a80df406c06f83071cce054c80d80df22e60c1c0cf86bd03ea068c3a783a51bce01ae0fb8b3b00d601ba0fbc76d1d0a0fac7af41f5a036037c15d8bd0833f406c1838af501bf006421083070d72037c0fb83fd08f214ec53f819f0b9607d43a2860517421d141f2839f1d16051c1e082810f4e213447494db03ca35e2302ccdf1a4a0e7c745817d1a560f04b4882b1a2ee536a0facd2f03ca35f20cfc1f70e3e1ae41fe8307033e056430286090e8a1e441f293810da24f8474581470f0a0f9c158814d03e9182638f81a327c118161fe8745060e1ae40fb81230c0a0b0e7a2874502461e441f286d11d1633041e083e7061e03ac37b810705860a0489587a68c0b33dc3c886d11d16180475b83c10bba1794679419f824634bc66f874506364f8474581a30782348c3949125235a239c0cd819e8bcb1ca43da453b877e387c283c7450a0d11e618386b901be)))) (q (q (ReplayFast.packedGroup 6 0x85406e875511ca449c09b94970d722afc6368c3309a6462a215c70f2d861b3cb12848308561a5a211cf7701ba108a215c7f90612123437a44238c965c2472383eb00321d3c1d2842181a24322103c6cf2c4a1a5ca39848b040e1bd21eec3dd20f6368a1abcd810929080e3c884210b5502fe20e82030836015c02980be84073e34246820326720d5c37a44218d56112220ec203052e4ce49d6441b8406006412144178da21e449c085ab139a089c08684f3082e106c3f2870d12363a2a20dc2e11256184c30085cf266e01aa20bc5ab044e13cc4e686d10bfa0984018961087fb14b439685e71d3a0aac44e88fd11fe224444d919f0ada011c46e84650fd1067e47388e51142449c0cf43fb89be12d447b43f38202481c3ea82990966590a1f8d1f310e215ac27695cd28290f7e01e807887bb41ec8e543db883640721e9d39509610ca6188832887735bac55242d58e1e0b52194c3290732100a1d6c02d003a090a1d0d04b09da41421c4c12307d90d9e04a808b011e422c79782a120610d961de8ac2869311441a4866886b71c6c3c791368167493c05980b504fd0cee28c833a86531e7c1888328857b150c38e864505790d5e35486ab2bdd0d4e18883df08050d3632293d4864314f42e586451f7611141908932868b090c9c7951a86770dbc3784335877a5592197c00512620a9c7ac432987b60f7481442fd8292114cb6142d58e261c5c1974241ac1e0ca412042c38e8a3a2c7df822685573ed474e40a38346028c15542bd89523db2120c5cb04810aee3a28422848314f48d8422183364a3210fc5ef2cc90866252958e84270a4c0e541878e8a0f94745822707ce14520b7c7910da24da4745878503ba145209bc51d026e005c184897f2b961aac37a41378a3a005c32a81370f3a05bc34f8f97044e3f3435f8a3b0bba1eec8358c2b29f614fa0b7c1370032037400b874f074a4dbc3ce8625003212cc32a8233271610ac4a582210b364b8436a86d31c4e439418980eb1476165430181d703ba076c152874d01fe084c7f790c91f56435c289901f010a04645f78bd50a06018c44484650432087c3d54137803203743a7865502de061c34f9647044e164401283a50482192cb1286cf026e4cdc3fc848b04f5090630c83eb2102303c8634239a59a4af20c3c16f003203743a782330b2200949938757074a186424b88e721d2228435d8aa717ea4ca40c38bde82df1d3c11c80190b4603743a7865504661a7c3ac82412102553c3aa88f110ca0fe417a86f50d7e05ba120c69f01ba329ca118c56847303743a78019074a195411990be8443176c05394828427090c1f88314840f4ce413d41f7840e00ca0fac6bb153d072e2e795ab04250376ac6852501b905be68d8b3e828f199419d413786a61ac206ed58d01b9037e9368b292d210376182801701be59bc35f80dd07820fb40ac41338d762fa206fc017239e1afc06e83c108e503761888814815b1e7c1da82aa81530fb411c88f8802f006400b404f9df619fc79740258b3605ba00bc025009e508c00b404f802e037c34f804f004608cc01180df0d3e195405480dd095204cc05681370eb2051c0f28cd7085e332c7a38cc2828f079464941378e9e420466d8c97199e0b547ab40ad9296166c05641339916329c650894b0eb205f46519009193d037634f96bf264e02b6a6c8cbc81532dbc5b68b7d16f61b3c325894b27aa2ddc62a8b74804b008c119802301be005c34f804f004a1954054869f0a3a02b406e81330d9e589423d86f5050231b417a8849279e3122099c74f2102321c63c8c4705aa320206ecc59187a314c3bc8c50815b1a7c9c5894b0d7e321c6178c5681531a7c254851d2d7e321c0c38c56809f30e44a585c4804b2d745ad8b5916d208cc3ac83c312962dac5b08fff16c9005e01180df0152038c3c886d1028e161414c824102660fcc22d8025015a1d4c4738837009e037418c9181244e088410d81e50ea6239441f836711ce212c09b865d11b6045c2998539170a25ac00b911f2ce24aa41444137970e2eb488f85ff2ce2057c14481150395037601180e307e6116c3688791015a1d4c47281e516da2dcc5ba8b7b0a660372027c0df0046038c120858502660fcc22d86d10f2202b43a988ef116e239c4508837057a175c0278319244e197446d830923324da428484c50c52177443b404f9942013c5b740ad88b6037cad880ad0ea646b447388e5109604dc0fa8ecf1a1234146e08d1083eb2ecc5dd8dc1175d04de6498cd52a86037631c9678815b339c6518b951a8a35346a0817d0c7214cc3818f1f114a17742d8849710ed009606f80a90046038c0a382410b0a04cc1f9845b015a03743a988e703ca0092099c7910da2068c298907527c201ec1f440dd98a230c41d68c3d0e5640243a98c4f11ce14c4425885a815b31d461a8b6518a6310c395817d0ea645dc2ff40a981be051c19a80a9015a04cc06e8afb03ca037c27c8b7d17161cac91381e7234e383451440dd99ae10bc5de8d1301ba36b2099c0df053207d409981e509f223e42f18a82826749cc472883f224e239c41b872501be07dc09982bb27e6489c18c8367026e086c32e88db15e24ebcb2a87790a723e441e989e307710aeeaf98c8b1bd623e20fbc4f9172659545b741f5a4e623c443288e7106e037c21795b111f2) (q (ReplayFast.packedGroup 6 0x221c907887f24423a3c1c084270aca45b42d2825a88a7042482180830216413c07682d103861f52227c491088b000c2158093209610be7798e71006e042c82784e101da0ad414f87cd100e2204444842f209211142868db5096612dc224cfc92d4e4132222c10b209e18940a685a50982109e07680d3281e02647488426885f138425f850e8857040c73892bf0216413c00180932096040c738829f020a410c27080ed01ae1ef43e287c710fa20cc44685110c4a414c959904702fe1db43c1905522da1b2a14fc5650af21fc47c5410f820639c482580ed007a01d43de87c724762234085904f10e23a3c2b281052086138403380ed273e1444826862504ae3f2404281bf02c62e642244093812601fe03f8ef28127000c24190490aea042c82780ed097e043c82181091ce210bc87c905501265a2c9cf904c81274124085904f097e024c00180ed1c0223ec14f904d09be143431286dd1fb50a7e2db8f53227a0532087c10b01260bd4245810e8007000c085904f0c4e4142001d0510006412c03f8ef30106019c085904f053e113c085904f09c61114738810920860b3481f842b1112221c907887f0d56413420a84b7149217ec24e856b1f9216940cb8f8a889f41542279043021239c4085904f085e51a2227c08300ce042c82782d3053d01fe082810304f9000e828800300fe41342298ef3020a113a229d051000601fc82684451ce20424227d04305a60b34224d0550d5640fa222c10b209e138c215842f91120ad691d8e7480ff042c82784e300fe2224443923b10fe488415a9043020a04247798e751ce10ad6085904f05a20b3482382b51de610bc8248e75090a39c2217d43b0f9616942d4819914b63f2215ad03f0216413c0818e711f5a401c15a8d9c80ff042c82780ed0a1a12dc77981051f26410a001c10b209e4144271807f1de6040c2158e710216413c07680611112221491d80b9000601d2215c10b209e03b4288407f8106042c827905109c610ac03f80b88857042c82780ed110a143425f8483209101fe030807f1ce1109e7aa904d084306640ce8fc9023e506a085c10b021a09f204bc7bf2442025a203c1c50386070482890471f1615e475143cf877a49cc1e388e711e2212c4328dfd07f20bd40bd83cf12fd00ce2a495d30065100609188f88427062c2a594b6814b0ef416482c1014a084a149c2152035055e4df815682cf059c32281790526470422c8548869f233c1a78f8c87fb0bd4140852a87c34a0c098926d106a20dc91a885f11b21e9a1edc5e910510e0e1f086d1080d0ce638e8400865f03dc40842fd9cf604dc74342bf8bce38b474e427f8b764972097c7130e2a04ba11dc5612c5908de2638ab8845f2f941ed42098d762a3a004c009092905161978144840f007cb584201857e193a0dbc80523ca201c8fe81191b56060c2b285a50c31063605f866a82d7085445741698e620d8cadd918a82bb224441b868282970f1c34f94a70d760fb447c91a701fa0714a6f40d98746498a05ac83d10a2450a02dcde92946016c2588f8d203613fc1a793390de9016ea51815d1bd2024438e80d90dea1be435387970cd219ac367805b016a0804762893d02d6168a05ac14b1bd203648d986f529461be43cb86a70cd21b3c0b48091016a06341d291b8831b19ac334805b0df21e5c3b0822f0a8e15dc2e04169816a37a406c86f50d4e19ac334805b0862528c36786f90f2e1d8435586bf236640e40ae814b02d6006404889330e3a24f41aa821504fe05a20b5cde901b21bd435390e082d31c7432a85c10e3217747ed872302d206dc90280b082d330a40b587bb02d105ae10486bd040d05a60c6816902d60cf20c6cbd30d7a319a0b5cc9902d231ac9328c73285e32220b4c83b107a2254478875502d2369a05acde901b21bd4a51814b0d4e0574a1b809102d656ac0c6836f0cd651d403f80b5021d05ae11d866a81b30c4480d80d902ba052ca1b94a3012240f40b542099832308c60882ab1859081e6b28d871b0635ec1fe8d6c82d70c2480d80d90b6a4ce438e8019077e05aa0efca8f0d7a2aba0b5c3a9139d05a68ae8baa81b3191433586452946024406c87630ed2081c17e40d99bd21c7410483a90b0637a410486eb294613fc7e696770e3a4f040ae82070d7e19a421880d905ea052c0489475047626fc13681df02d204740b584271e9a08dc5c88b8f172e0aac5ca423787f221745aa8339046d0bf62e0827f8a9608ea104c6452c25081e18885bb0b66406c6f490670de21a9c15c86ab0122052c334841f0032081c30781db037a0824b1280d90b4a1c7432a83bf047609b40cc81b1022258fcadb874d0e9e1a9446191e5030603447f24209a036052c10381db062209b4b1f8420840f13f404889be82bb37a4048879d0df21bc427f86a70cd219ac9d2805b02ba17242dd940282bb288c0ae822b0a91081610288d683e34ce4379414b8f224cc436884fd1f1a1bc437993a50c26255a0a4c0670112139c908414388460254091864b2c4a5afc3678e47029245d43498209084a050c09b8382828714f417e80330396120c0a18fbc8293108c367874f02460374b12842b029605240a183a504fe07c4104820684ff1c8c21186cf27160254723874f02460374215814b026e0e9409887472d7e589489c86970ff20c2437a849304fe) (ReplayFast.packedGroup 6 0x153c076904f0aba15848248591023212cc0348e710916157c829904b02020e048b6859f02564c9c27f86711d1e55d43c88121021d04062088873241e21ac4449439200e09bc8218101106104ae22b94772a4901a670080fb007a5bb43df87c710d62234034843b0882412c2078413209a414c048968b21f2199482a90071bde1a2c4e141198232158482480ed209e164425e8afe823303b4827859f02322c24394875511ce20dc2cf8b090ac2412409890530032048c5578f8d158a051c58241198ac212f4824410ba096122473840ed81da15742af85910b56043c0858e6281db158482480ed0a9e380427984930abe1644243859f1ce23e34829904b082218ec80381190bfa5074084812127c21b444e6830522da0ae420b8b3c8243015c2ae8e0104823e2c2b5905102fe411c1c3874d062a498c0684119892639c42a785612092414c243904b082218ec8038f8d0b22157c2ae842d006212bc08780190fca427c1a2410f8c3255ec828410b9f3a586a076c4b30a9e1584824849301da39c2084cb1f1b422c82076c0f7007a121c03a904b0f7e21ac03440d7892639c206ad04b149211bc826847122d9033e24890488173006404ec11d0475024e07a9637013101fe08f814f02aa06640d2854f1de612fc412402da09641548b6909b2559009e03f848b2096019c249904f09c203fc094802d092241247e48f55022a066c0df80851c02414431381031de6024c82381d928820e143eb802720860fcc16682d3207e1aa482a4027a0a2414c00c8027092241247aa826f05ca40948038665013a3a9ca1487a922e5027624995ab2d8602741b587610baa1d742d1409d84de590c2ed87a928064eac65c4093810a4a741b09043207e0b84159829680ff12448248fc91eaa04540cd81bf010a380495290510926122c827905320960e8407f8627012a019c0818ef3009601fc0b9817503b20b54823929d06c2410c81f826f2dfa4d0c80383d91cd2176c33289fb28060f7203fc0ff0aca3a3c907888911e901de00c8152808300640aa40038d564152000c07f00ee4144085904f0c4e138c076808308561434443888511164884404800303da02640008041006e02e48038e7104de410c17b809c8007033c7aa800301a606640ce8092819f042c827807720a2189c27180ed007e06840819049019e561c04c40cf8006042c82780d7096612dc9d2904c800703540848fc900060674779400380ee000c38b81090c66171c7e480d50332033c0cd8f5502420144b6684af126d042606a81990006034c7504103897e561c3e540d580ee41440e2810b209e189c07681eb00ee4144085904f2462203203bc0030216413c076842708ca01dc82481031ce20f7c01e87bd0f7e1f0c3f99221101204ac7e480d50f9601cc0f58ef30c4a04140a690430b4a0fdc0c190470232114a06ac0772092042c0818e7107be1f1c44687c31012000c2138465209e03b40848ef3020a410c06a814d0c4a3b040f7905507ee096c82340d582123bcc0958fc903363d540288003024201dc8248103021e042c73883df0f7a219c06a904f019e1694a1d904d084a24dc0a7412b80ee412408581031ce20f7c3de886701aa000c82780d302560644a32844e821301dc824810b020639c41ef87bd10ce0354001904f01a606742108fc9209a04ac0c885a52875040e06a800301a6040c779847300ee4124085904f02063bcc25f810920860354001842708ca1f2c3e487d30fe622348b5905504020df468a825b1f1622647e442018216413c0818ef300ee41243e587cf101204248218003084e1194076930b208d035603b90490216413c0cc80d51f921164084810320863bcc02184bf0f9646bc3e9888d22d64154100904708060fdc16889ff23ae138423dc48b2095116606a8fc9033201dc8248003084e1194085904f01da39c41ef803d1ce61ef43e180731de61fcc404810503d6410c31283f7029a411c2d2837d030604647c540d5833201dc8248003084e119438887170216413c07680d51c021164738806107be39cc91d8ef3020a043c04f80a120864d749c6903f209a137c5cc4459833201dc824810b209e03b4084810320863bcc25f87cb08b21f443e98833111a45ac82a820125ca411a03bc077092239c2239c19d1d423f22232c1c30382411c229c37d1f1510860d08420885f39747e4407788ca3e2c0e0807100c2000c085904f01da120c82584e1085e041482192bf24762e6481f820f00ee0224042904d1f9204ac00a4077800601c4241904b085e0414821806108ca3e2c0e0810b209e138407692bf24762e6481f820f084e1c5c0698453208e058c82a907102564dec03b445380e2120c825842f020a410c085904f09c2018480b87bd08a511960018427024e3f9a227c5a5089d116600187110e2e03547008299053a1162227d43b2099109e23284270aea412a213c44f2092040c77980430216413c25f85651d1e21cc43f9221084d11962b2844f2092042c8278e710aea412c01e85f888b34d7481f4453a57e39c2227c10b209e1244738829f8aea0a7c825444589be4132215c10b0982413a210c4211ea9109e0818ef3281e3d5407680d30132109c0cc819d0b4a024e2c38fc88007000c085904f01da024c825806709c210ac7798445089e412425f804308a6411c82988311112))) (q (ReplayFast.packedGroup 6 0x54824802d1eaa026402585650aea15e48258f8b09c23c44031d14d1da9012e04c802d1eaa012c8259139271a16942458fc91cba39c2025c0991c02018c7388ea72c860ef4025862f0c561daa025c0631ce2590c14c8ea70332012c01b904f09c2019c04c80ff005a3d5412b8fc906d6021408a81bf0b9e186c0ee904706c240fc355934320aa410c16f931680c700dc82784e1002a412420880670132177407f802d1eaa011c24b96ed1e9e1ef443887f31d1e1ccc031862504ae3f240428115037e066c3f181830fea1e8c88c8533063619048b84063806e413c00a90492dda1f0c40484e100ce026407f8091005a3d54000806301d60b2c0578fc904ae16ec13f862f0c4600bc4a882c6815f02140df819b065d026601b904f01fe01e682881c50c4e01dc0f581991d4e49147384077802a4124403923b2dda39c423d880300ee0054824880724765bb4738920f20a200b4747806907e2009e0138f8a806f121c01b400385be000c16d40778aca0054824887123e63a3c825857500f2414200ac02d1eaa0054779848d00ab068401f4015883e00b47aa800100ee132c02a80af033212447388039091a413c07d80750f7e474400a845d0a9e04fc08981151f16583c7e4401580aa000426580af26be192400a80b1274e173c04c40b181621234827849100ee120c8258e7101f601fc46684e120a6015400084cb015e13f427f90512b5641548b6869704d61b1204cc00109964d7c324801500aa02bc9d3818b013102c602a8001099602bc9af8e0111810266016836a812714042129139096602440168f5500020a94049806303ae07744028803101a3f248239221111a066c05888a9209e40fc355850d09ca4152049c64b01d6186c31186db124a1b9a021c02d1eaa074c217403f808611ec827802d1eaa00fc27080990126412204cc4910087413c0168f55007e39c4260804280f300b47aa85650afa5bd47c540778906412c02a84cb00023dcc9af841f0aca00b47aa8491091a1644738904f20a6117401c80fb09c2192403a807f002a1ef4444811110e201dc06a8f8b0af256aa03bd3bd229613846d594151f9241448fd827e806f035c04c904b005a3d5405c87bd0f8621c440480370332068477989d10b7641441f88ea51f1500de000848d2092414cb8990550dda101c03c9043135201dc01b40b9805a2ea47aa4099805a3d542498e71007203dc91e904b092639c407b802d1eaa00e47e481bf0336142424b81eb091a01d472e90490f7a48ec87e887123e602646d58f111f16076c1d040b1805a3d5425984c9281e3bca04cc001135213cc0168f550fee1fd404c904312560b944554099837e00044d4807920aa0264243904a813306fc042806709de058a03cc2e705e6410c823807781fa4c2a034c5650ad6583c7c54063805a3d540ed81d71f163f240cd87e680af5bb496683fa80a31404b4585bb1cfe188a01bc1d5208d00b6016859b00ee380401680371de600040288057006e3bcc01681ad1c020f5202bc8c10161010625984cb088a143201bc02d03321894020904900c639c402b904f01de39d401b87c30792414202bc0571f92069c0168e010c61015e0318e71005a189402b8db480c7033c020c04101ea03bc06b904e80830664016862500823e2c03184930916413c82584e10205018e0cc86251ce2015c3f34041805a0664312811d254a41440208e71038a07ac02bc2b5100d01062cd8040808739d4077850a805b414c01680571de604040cc80b92092010c8258411092639c473a88df0f7a0a6443892ad20aa1bb482182a7053a401c05f903e80873bcc0788043033212247388e750f7e4884261809880af0404016805701724124700903b2d8e06b40d282990ed61bbc7e481bf20a61ba4821808520aa03f41698b7f07fe042a02bc0b9209201a48268063023a0104738905302320544028805700f23bca08cc0b9209201a403180411ce200f4826819902323bcc73a80ef0972142a08cc063023a01a400c956e80c73e2c031904c80f3401c33293da80c702e4824802d0926121c738904b09ce2e0c01684872096018c2b2856b00f24142087c4f7007a412c04a8063000203dc0e096a5256a3d3c3de916d0fe622e475182cb208e03ac1e281d703023f2203cc02d090e412c27380b92092124c738803d20a6022403c87bd10e25a7c8b68ea3208e405c376904280f301e473840b9891a00b201bc0ff006e39d43df87c32442202404c92fb1b6a12cc224404d81fe08e2020c11d009a010203fd2411ce100b68278069000203fc05c9049021e39c4245804d2096414c00c8411012a054cb46807f033204747e48e971f160464828812103d20fd409585650b461d3c416802d123e411cada80d082572edc7474121900e06dc907882d055a3a3a08cc0ff0c4e0fc440187e6821f040405c90492dda1f0c40480ff00d206647398ef3035a06940d78fc9037e07ac3139051053e482c2d140b98202043c05c8f8a821f120c82584911ce203fc03487f10aca15ac2d19051105a19e430c85a50382066403491ed10125ab47378fc907ea047c0eb919b2c5a57dc0689046820301a403b4093897e024a076cb0516121a7c583406981da413c2a78e010ac215742af90490b22046425980691ce2122c825905302020e048b684db021e09dc1ae83a8821f) (q (ReplayFast.packedGroup 6 0x19444a0844b285204c474a804b13ee2b82026c0190097000c0268047955e02e480d823503bd000e55f80af0152000c55c8077008e02ea001c0470176012c0018abc815302bc55f80a9046e01dc2cc80ba81532abc55e804b1572406c35e80a8815f167c55e804b21f62ae2023c6350b322af40258ab900ee2adc38e8725122e02bc3cf8aad0eaa011c3228f8d00aa239c4728abb011a10c42238ab5112220fc2a9893d0e022aa41d2915f185e120c74c40af8b322af40258ab900ee2adc38e89172326239c4728891107e02bc55680470c8a3e3402a8abb011a10c42238ab50aa624f43808aa9074a457c6178e990d7e120437840af8b322af40258ab92326233c5578077156e1c7448b86451f1a01540468447156a24f405880ae81772ac455b876d15665a3c29680bb0f2e033c55c937d0f2e14b43978915122210d421c8437155e378445986bf11223a7415f889d233e23fcb49889b2d0e138407f850f111247f43d588dd0c7a0382067cab3116622448ed915c81772acc55e804b1572476c79e40b98d722ae2025c20900962afc02684c68097033c556804b017623e405c85dd156a178c55b8a4b098d02ee34f80ba8173033c3a78aad009602e447c86bf0bba3dc426340cf81ba3a0c55f80cf01ba245ca3f8fc70685033e06e81230d7e39241f640bb808e2aea05ccabd155a012c1f640b1957a03742f840af8d7a2a3a054c235151d0266a2084088127024c27484f1220d024e88284eb2219023e1b68174811b5834335407f87ee43d203cc72d278d01de322920d25c219147a48077271619a4291805b0b5e1724a018313123d01de322901b26721ad2034c1f1139d018e00c8abe80af0f1c05440558a5e067a001c00329f22aa2026c04d00aa1e6c55e4055826e2ae4368834d00a3089c2d5861d1f19013648b818680071e7428f929b1f2e1c6c2e9891700062afc60286d908da055a001c59715661cdc1af82f51f2e1afc00183111559012e1e38aaa808f2ab47bb8aa92c4a0a045148aaa80871be413786692aea10a41ab4041842612a4a0895cb05e2029c0c78455052a05e201bc0310042090a013c3091e9500566c780271a6a33fc00a86bf005a1b446c8402d878e0e2200acd8f004e34d467f8015181a28d40168d910e8a006463480371b161ae41f28d5f061205ba01bc9cf0502406c10a9265106a59cc91a8270805b048c67f83c7080207141c4927311e221941fc8a31002a13c45198e56804f33fc00a8c0d004e11dc6c640279b1e1c9c091875311ce009c4258837002a303418d9265042a52ec14083ab07820d0a00ac6bb1b16191400a4027803231a200ac6bd241a357a001c3cd278d000600a802d209e189c001904d004e412c000904900ae122c7384027804e000482440278006413420a8015005a413c31380ff09d212d402b850d1ce22224013920f11a9000601680371de60054827862701fe0714000849100fe201c444804103d500b600a81c5000641340168f550096412402380430926121c738904b01ee01d491d81488087010c06b40278aca00542ee802d00d215ac0134043817600b47aa804b2092011c001904d002a13a403a87bd090e412c7a783f11f1601340219053208602540c2916c8087000c82681d31d3e010a026c00105a20b341699047207e415404780cc8097012c02a8fc9011a01340e980510006413400a84e9038a00b47aa800100c200e407b80750f7a1f0c438886703c6202416581eb01d613d482584151492177c250404d802a00b47aa8f8b091e39c401c80f700ea1ef41f8804c80ab0054001904d005a3d542d48e5d00a3123c738404d8902412a025c02d1eaa06640d084cf1de501060cc80411ee5005600a9050807f4acc80b882a806f00b402a8f54802b00548258003209a00b47aa803f006e15942bc8a4900c63e2a01fc003209a0054825841509ce019c044802d1eaa00042468491209e39c482980ff007201d404a807f0f7a1fdc43891f308d645b448f90470386405c80a903f13be075c0ed8fc91f1604540cd87f52d4a21240b040378006413400a904b09ce019c044802d1eaa0004824803709ee124c738905301ee3d3c95a809522da1ef420388b9059603ac0eb81db1f923e2c0cd810e806f0054824904b20a61254001904d209e12d40168f55008e139c01f8037200e199424f403f896a011c20a888910da198421e40378006413484e826f20850056001904d090641242098487209e137c25a848b1ce25bb4a1587bc801f3e8c30c4003805a3d540018ef3034200dc01f400380961324827800f20a2189c2718003209603fc259850d09160134738400f8006412c02584c9209e03fc0168f550aea003c245968b1f9239c472e85a50126189473f8618801f15d40eb80508007003c7e481bf010a005403c804b0992413c2598091000201dc16580eb03ba000c823407789c2019cac9400f802a01e402584c9209e138407f84cd0122000470081d701d60b2c03b81a90ed618bc12b85650af23e2c0e0800e80ef00542dd8192802b012c264904f002a412427080ff096600b47aa905100ee071431381eb0a1a066c4448fc9241e01a474740798096132482784e101fe12cc0168f5509fa128c8288077038a189c0f5850d0332066c4428fc907e252747c5404b806e413c07f804b09fa01e2025c037209e) (ReplayFast.packedGroup 6 0x61465b89c913961a7c0c88cb1275e4dcc7c885a70d8607243c04191a32623c443284d3191a0fb48db928502831afc2ee82f51b7605020c2cc2f0d7e36ec8c988e5224e518c2f585dd11de22dca9e83cd2caa23c44328137002e079cad082f505a6050450d8a19240d05061de85cf014a06ec0e540f3816604dc6be8759026e32cc1e686bb143a287c6bc869f29b623e41f688f109e21b0c432902b07f102ce06e81370c0d001e0c883110f3e061c0c286f9000e498c188958d01663fb4249827d0ff20a0c5524007a4c60d54188879f02464284ac680b300d63c7420e80f3050641e416692570282001c000922b04ca3a4a0c2cff3030906461db9094831f049caec4187921e53e40c2d70b101d060693680428177006405d417f8d7236c20bdc79f104505e63588eb10d6905ce32395a882cf4a5c206416380b205866f3876a82bf55ac047871882b3049ca494139978604e46ca41578f2e53420a8c797226d04869328ae08087010c06b805480870154572804315b205440ac8a7b02ae0484574872d029e2b840af8adf0d762a4c0f280ad15ad057e0a78ae102422ba42f1877103ca240435d8ad7116e2a4c314850906e505660218ad90bb601546328a930d76055e0548ae282a31afc0218ad91bc20152021c05500861afc4b7879700d1010e0a78ae100aa1e5c0908ae902a214242cc859f15ba2b6c1558431086e2b8c021866e82a3053c570812115d2015415f859915b9053e2d0805482431e6c02a411580320e92057d65102cd01560908ae7015e2b8c80d821500aa048c560808d803253240254055829e239489380af15c62b9c08a901b0e3a008c5748725124601dc570864521f63e340468adb088e015456f893d02a21afc3b983c100b6055690295f882a301a4888879f07d6016a0a7c02315d249cc5734115815e233c57140af8032008c5748ae7029e49cc473804b0d762a4c0d1811514f6057456d871f015e175c2c7909115c2079456b411595ce053c0118ae900961aec549927311ce224441b80af0b222b6c03d84312a2501ee6a59194804704840118ae30d762a4c0d1874312461ae408a8ad900f616149f0414f8d3e1d6457241158d761ae4549852115b1008e5738019022a008a0a6c6fd0257048c3a9411591d2012c0a38ac101c3048c3ab402395ce0064025812101c20454560872b0e86008c56d94d90eaa532453d88e7042a594444882bd0cde558c56f411581c2048400c871d0e863e34b4a8eb7040609d2070c86102421d0c49183e5025604540708ad682572b6480d86bd046a2a4a090c12b024201dc5714147907202e2095c02b0b4504865738019009600ac56e872915b614b43aa88e711225224a678a7b15b204dc09186bb20fe2a4a08cc7290ea223bc45b95370bce28fc36186c12b2618a208ad381070502b69bf80ac81b7036c0dc400b820e002a047c127011d04460e396ac821f0754965410b8d3e1fb2084c73702bd040e93088fd0cb647ba080c12324e503fe4258d1680d301a480d40f582fa2b82054c59901521ea203dc61503461e443688e8b20ea01ec187816e81e30c5c38c40ef8e8a0f94070ce8b234605ba06bc6cf0e761e5ca72961880bf14f402f84d90f620694a5b40d58e3a19140c6838d069d033e22f8ee7026205ec26a40bbae0223ca05cd4d7203502a63cb844d293e1474021404f809e3cea02cc81f002e45ca015c0230b3e00ac011859f00b2425c59c40598b3e008c02c8a8b0b362ccc38f86b91612175c0f2948515f101662cf802312aa0d2459c86b90d762c248658aa480572a9435d90fb167100962598058804702a42c88023024643ec0128017163a428c5678019009653243aa821511ca01ac89382330171009601190fb02460094b12814305022b3c5718a291e862bd2012c02321f6048c05485910b3e3d7422d8109004a1d544729127017202ec8328233082d009601181230d3e04dc8074023a1f60094011802b12920ca2015c0230b222c74054875711ca449c57a802b1676205c571402b804600944a482c2804b008c0548025005643ec8118af48057008c2c8802b21f62c72015c79f004a008c05485910e521d4447388370056424ca9a8451042a010c28491650032012c19e94e90262017c565402b8e521d444738acf150e228441b8ae303f60064593804b0b1246048a48e6a804b013401180a90b2200940158349159e2c748929129017715a405ccae31d5a2cea012c023015216443ab90fb11ce23944788b1d159e2bd4425912710ca54a49138b3b20ca2a842b78ae2804702a42c88025026e008c06e875711ca449c35c80b195fe2bac5629529161641942a240af8d722b62012c0a90eae239c4508025015e0d2c0ac40af8b22175c993851d12be125c25482c31646446c5964025815e02a43ab85910eda02c49938025092e02e456e8aef18aa2c6205cc8e5224e239c450911b15be205c57840b1815e02a43ab88e5224e164435c8aff15d6205c56c40af81521d5c472912711ce16443cf86910a6e02bcac68e55061a16241dd86b9160102be4508ae912b62c8c54681fb0d761ae45968aa7015a2c2a054c59b0b222c6c89288e7114202a487d8b2f0e3e02bc2eb93270a3a125c25481f5164a2c6c88c957b297e4f82057c59b21f6478c59740a98b3643ec59791e30b36164458d87130ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c7838eb301ce52e48bd85b90d523db2073c0830112021c7838eb3036e4a4a05dc71b0112020c04381a1066a02ec0738f071d6603a4a5c94f32c12043c096921281d316640d080830112039c19a80bb2af63cca073c0bb066a068438d8083033a03a4073954d09fe13ec1f781a70372065c96585bd094a1ab438c819b0e7e1cec0dd894d0366070c0c3419d81760cd40d0871b033a39640d381af0e720d6ca5c810f07a506be1de8e590106021c6b08f032abe021c0418e59032e3b3478491390336283c2b581a2834f068472c80bb077a53cc0d392890589069e04181a1010e3c3405d94f31e12396419a83bd1e06069caaf819a833b02ec19a81a101061aaca79819d0e7a1cfc39d83eb129a5a2c0d981b9030e065c0d741b9817653cc19a81a1010a02240418ee91dda3b8c0d3876f0b26284c4fe8a5d147a0f0c7fe89e1114e21447709455072e27020cec6ab033a0ef4aaf41af838606ea0cec0bb29e60cd40d0871b227212c41e9802f0372065cb04819b0376070c0ce81af141906760ce88b10c521424a7341c38346020c0d38f310ad63b620ddc0831e4a3c84768856b148a29342f18a40837302eca798335034202140418ee91dda16640d38ee31d863b820d3c76f034629942ef8a5c81770cd40d080850106021c05d81d703ba3acc76f86ab22f6166430c40bb866a451c0d0871b010a020c04381b9034e13f492e861b0c3e00bc9ca80bb049e3b7c77086ab06d245ea0d3d1470e363acc96585b90e3206ec30d85930032069c32289468377020c04485050a02192c79b8f29129a19cc79a41b986b6187c27e84f714e106de1ce8f18835f29941e38ae08347281c52683c713d506861de871b03421e3c9e081a10f1e006405581a31046069e0d781a70d72286a0d3c0850112069c7fe41af8d7228520d3c1a70d7226ba0d3c8a710a2515435c89e4834706843c78019010a022490289f314ae26e4a2a884f104622947fe8a3683430ef4ab28797104602ac0428089034227f452e8a2d147a3ff445386b910a229bca2a823d138106861de95650f2e208c05581a1033a223c0d18a1b0d72481452b41a3810a022486e85e3114e229442889010346278c50194551d5614bc4d6849b138d068e042808921ba229c428808723ba24820d0c0850112021c5068a5115c22c3c8bc91dc833f07744b4419d810a021c91a819d141229748ee89ec833b48d444f80850112021c86e85b1218627f20cdc19722721c6c39e93f90b1a0f4c07385bc832b1ae450041879df23ce433f8f2c830b17fc4d3410b9306033e39895d0815b02b42d080ce81b7021404190370095033e08580ad076a0f2c51c80db109e27e41da80cf015a1e840428083010e51541d783b1137a0f0418f872113ba08c41c98461006a06542029275055e3b7a06dc0cf12f602b43d080850112020c40088a5206e3ff44de890b14b1033e0c380ad2b4e1c1c00c89bd030a0f042ea83b70f42020418690d513f20644067813101b606d40754187933a02b419c819a830b365c056c185015a061c4a9419b8d7629aa0c3c0191272066c0ce819f0b3e16640c3419f914e2144a2a859f13cd06762cf89b28337012c04480851ffa229c4288193a8aa24820c8d15128a9061e04280891ffa446c5174185815a298c5288599148a14cc0428089003216c402588a710a2515457040ad815a04461d18186809f25340418087009e04447788ef50d5619cc77e404f929a03b404180871e161aac0274111810619d433b8f310d56283a076c089010642f477b40ad81da29ac35d899d015a1ae451340ed81da0c044bd40ed81da00644de40ed81da042e4ce86bd2b1a289a076c0ed0b1228e2076c085010640dc3fe923528aa27e2058c21d291501f606e80b300fa03b405895452a8e239c09b80dd0d72348464d852d285e337c32d885881e7006462640ed81ba01f4059954711ca449c0588137002e1aec35c8d2717e2326c66f8ead20ca34ba058c0dd016601f409b86b91a4501f635c80f3016604dc0588aff15b2536c472883f224e239c34f86390e4e005c0cc81370d7601f45ec8cb31046205c3c88cba80fb212c1e1911f0bfe59c442c807d051214cc93e8110816302cc09b8aff01da1ca43a988e5224e03cc0598137002e03740a180b11af103b60798137002e19543a7814301d903ce059813701e6025434f86b9030a356c6b58caf0032391c62e8d6f021633ca0c2d12511ca449c4738891106e04dc0c286610cc64574932801918b5061609b869f012a32345708cf92a52391c67d40f38d72006402580b301e604dc3ab88e7112219546568caf169a07348ae40f3816604dc3ab88e711ca20fc4788865030a005c1de8891109620dc18c94e9042a5b8467880f319e5061609b86bb180e2f645f3872b14520644468967081e717d48ae40b38d72037405981370d7603cc6978d2719361644690919311ca449c66f84d31d5659542f581850032312a0c2d19311ca20fc473884b002e066408587a7103626641f6955503f20b6432e8657022e073a079c59101e602cc09b86bb0eb2553c0c28cbb1b0a536c47388e511e220fc4328cfb0323212c1e19671223e079c25583f8830b005c09b8a97030a358c656869f29b60f3447388f9109617742f18d5d0b9e486cb428cf0830b04dc00b80dd2326239c47288a1224e) (ReplayFast.packedGroup 6 0x36c00c80ed29d202ea076c84b006a021c4d3911f1355036e06d80191142212c01a8081010a021c4dc80ad0e3a191411f822d0a9226ac8ee89c107621d1407840db9096064a05cc74f00a9029e00c80da80df00644db404fa3ba27ca01ac04f014e00d40028085010e01bc06e81010d2227f4a45801e80df02e40278085010e00644dc948b13e5013e05c8005014e01bc06e804f00da29ba027c0a7017208540278019025a23f4037800501ba295c8e789d90d7e4ebc530406f81da001401a8101024602e4053806f14dd03b610a80a7000a00d4256810a8173013c0538005236a473c902901b0172048c7c68ff30c3a1204925894d287a03b205cc0a701020ca405c411f8032269a085d4db1299001e1cc8006817300d400280a706223fcc4e695a4809f029cac6804e80df3344533894c809f00d40538005009e048c080810b017201bc80d410b8d760e641a99263134102e63488a6e809f00d4053800501ba013c89189d6809f1e7c38e8cdd20360e34a709205236a473c1158f8d0c8a3fcc24091e1287a013a037c79f010a0224041871d19ba0e34a708f351e3a3bac02d85b5065900d605388e70172042c00c884b00de1624086884b000a00d406e406f9096043403780db93ce51544d9406f800a0374425869102461e7c06d838d0e121c1c35c811f28aa27f403789e4823f00144e0806f135d036e3ff80b101b62582058c84b0ffe021404194550161042e473801901d2239c42588a1003204b410a8837010a02240978691021a047c1d9810b13da27f486e8ae0825f001406e89d729d226e2096c84b000a03a408680dd0f3e04b2086d45b137103a6450884b010a0224056810d28aa03a2096c0050a6e047c652806a823f212c1da80358d7600d2086c8a11096279ca2a80ac81731c7447388a10ffe02140448083017204343cf807715c200644d5811f076a3a0c4fe90dd13da0e34b3b94c4823f00644d5901b021f261c4508837010a022410a83370d7a1c044f285b12bf212a44f6410d8032042e473884b28aa012a05cc84b106e021404380190172515485689a68173006405c89aa81d33ff44f640ad810a022405640cf9096021404380cf134e42b44d540cf9096515441b80b981722712058d03712c902b64d98ffd136d00d632a80850106021c4c3945513020c2c1c98fa9006a106c7808fcf26f606948e140a7800a029c03b8a11015a04dc0ca40ad803200140588a130202239c42580ac816300644d680a700ee284404280870516278c058898a814f00140538293142201f400c8293142200147bb894d056202b2053c0cf11ce00644d680052992029a067c84b003202b2053c7570246271a002c005014d030e00c8980817751544e240ad935a51544f1401f80322702002c01f03ca001448440a7815a249a00fc93f0b42254a002c00513f2001400c89bd014e267404280870322522c09882152506289c35c801e814f00140428087003226f44fc948b042a087400fd01b14d5001605685a1000a007c1ce80850112020c78c80e91fd1001600f8005010a022404183eb014e030c4fe89c5079a02ea061c005003e029c1f5871b010a022404180c313c20f0c7f88f23035206ac90140c3800a007c05383eb010a022404183c701773fc40748f22814f021404489e3142628344e383d124b2213c42888a5120643748c58ead14121774aeb8a06803f021400f85dd014e53e405d89e3138e49649408eaa81770064a7c80a7003e17740428087017626ac06789a6817702ec00f85dd014e53e40618921010a021cae8948b0e5a1cc410a821d129a4fb44eb40c3810a021c0858986814f00144ac401f810e030c053801f010603a478440a78186029cb12894c814f166433880c3003e001404180872d16043c053811f149a03a40868a0e823f021404385e70e5a27aca378a06821f030c00f80050ce25a2c08780e9835603a2087c083010e283c33f8ef1021e49ec781410f8106021c0d1810d8ad6583c76640e98352482a061c01f018602ec35587970de613ccb08810d006224ac0c4851d0bf9030e35594e6803f030c35580c301761fe4042808329ce5c44b08801f01ae25340738edd1dda19d477540e789924802061c085010e39647ec80c301d23f5c4e780bb0c4e039a074c4c909e6098435885cf09a1039e7bd8994818702140438fd90d7e396400280bb010a021c05386271fae132490096cb24960e3c7e28fd11aae19944a340a7810a021c5068a6515c251bc39680d71299001645a87391d16039c05d800501861e0c04380851fba029c3588085010e192c4a6968b1fa619cc6ab40a781863964aa6878f0e36020430686b104c2194c2ed876b014e11540d68579025d030eaa687390e36021404187f90d5a1aac8bd81dd2d4224947a985b70142186c76e8eed0b021a74a308ee4800b039c39c80bb0e36001435594f322f616e4b50400581ce043c3b6871b01860304041808701d216ec12b81d70b72065c12792cb0aca530c766811f0d4e001478682291da903a60418087297251c40ea83e9073a3c02073c78f01761c6c07380e9025a02ec0428089010e3f54175958f011202140438fd5017604b470b8211041e1fe47e586dd129a1e3c39c871b010a02241178ff70cee4002096c7391d15043e3c7871b01d306a40d5876a81cf1ce438d80890106)) (q (ReplayFast.packedGroup 6 0x3047b5806f1e62002c26480af00323e340cc80472066085c10e8013160903061339061014e0d549ff826d2065029e05b945080d313b42ee809309e2007408e80e71ed601bc798405f801213b427884871f6d002627684e30bba0024053805f00d20304061c4871db5030624380ad815a1aac7ca40ad85320a7414d8ed3015e3e1202fc0a7001213a4276805f017602b42439098815b1aac05640bb890e4342056c0ad090e392a056c091020e033424380ac815f014c073405f814e002427484ed00be121c35383f5216202b4179837103b20fa2056c3f7015a43ba02fc48707ea02bc27484ed00be42c41fb90ee80bf0fd405784ed015a017c05d40b181621d6c08a40bb89da3f7c85286ab20da0e9c02140b78b320452056c3f7015902be1b89441249a4c940c740ad853202b479080e700a61aac810829b20f902b614e86ab20f9029e00484e909da138c26e85dd014e02b405d90d32c0238e485980b70ae615fc3538719024e02ba05dc58b0102436a056c0bd019602b486d90b71c0a15f448283f721ed02b605690d3216602dc3538e3902b202be92680ae816f2414057c3f721e102b633883f500e215f4347868b0d0a120c056803d00ea1ef43e291e7118e02bc13e80b1a64a057a057c35504a241a409186a2815b42bc867890507ee43aa053c3f51f4e3ee47d986cf1f8237c47cf829909065a2c7d785990af615c47b281150f8a048c46386a50caa19947c486ab062a014c8c6400987ea13a427684e3017a032c37680091f4e3ee47d980a70906099c7d785991f1e00f408a80ad00ea0d5423340ad83f2021a053c4250906454cb458faf1f1e19c401e809780ea02263de91e7242a021e3558f9880131bb427484ed09c602f400490d321b615f4212968b0906454c33890cf000200f4042c0750f7a479c90a86ab20ed002637684e909c61374136800901071b3c040c57d2d1611fc71e802f08c6204a004c2e70dda13b427184dd2c020d9c817800901d6041479582a10d564222004c2990dda40bc03880d30d56422415080091e5501be04b8ba8802701bc0098135087d01be002813f08661e8a034cf9f090e3e6a02fc12503a6094cb07857d1c29013e1ba960a806b0b5c147885307ad00ce03e80170c4a4aba006c00d161212643228033001b0034ac68af8801b003458484990c8a0034019cb090d7a51d4552400d919e0032011c6d10f2201a2006cb3900462d04368800d0a424722006c0350032012c021831b001a2cac545817d00660bd48c74035878259cc12a40338f220fd493482848047010c0068b2b0032012c1fa83c700462a2c0be923709aa49c41dc8285103e0e7c590402380860f1c59c801900960f848e4400d801a2d04011802b0032012c0068b41162a00cc20c8eb7164100ce0198b390032207c01a9651001a241c5a0403596120d640068b4100662ce43c8837e80675bcc0068b4100661aec552906501c500ce0068b410c5a21542d1401f863659e49b388350cce4992006c0550eda0fd40068aa5003e47642e789552a420dec00e802f0316152c01994b70c8a0b8c02d401f801a2a941fa86bb167201dc142400d878e0fd400f800d0509007e00c804b07c22c2435c92051671003615b807723a90016002804f11ce0384002803500be003402788e713fa217c00f83f907821e44368884700d22534a6d89f2803f0bd44e6400d806a021c037884905ea00344e6801e801b021c01a806f223e213441c80051092013c473872b108259c405b800d01820204a6d94eb10310206043803500de447c426814710920bd44e68a6e80df00644d38087010a522c10a901b014e275c35c89ca80bf00148fa804f8032212c01a8085009e017c0c289aa80bf013c02f884b000a515489189c4809f01bc10a804f00be212c002812b0e520204a2a89e70b2227aa040c9b30b2226d2037c05f000a01bc4258837006a0214044406f810204aa027c54f009e406c037884b01da1ae4057406f810603a2027c06f0032013c05686bd0185013e10a901b00de013c35c810a815b017c41b8005130253a419b814d1305022604485ff28aa047a044c9ab29d22712040c84b106e021404386fd07620cdc4d5406f80be212c0028081010a021c00c8089016201bc35d80bb019e04ac37d87230dfa02b419083b113d902ee01a8a6103ca25da058c03507ea3de2044d0fb00be212c06d800529b6050c4a6406f806a26540f2895c80bf02c403780bb0896212ca2a85d7114220dc042808900be46642d889ec8177212ca2a833313ca1af44c386b9240a0432056c8a1010a02242d840a7800a04dc4eb406f9096029c47291270176030c03780ac8163006408040ad909603c445080830162006405640b1866603a2041c84b000a022404184a90032043408080b1026e02ac0918f348203212c01a8085010e26ac8ee85ff075e27044d383c1063901be061884b00de03c600c80af935e51544f2406f811202144508ffd0ffe020cb2880af00de40dc4b940afaca2001400c8081015e038c05889c08187013c80d884b0032233c4d79455021d013e02786bb0186212c078404f9142212c01a80850112021c51b8a211ffa295c483804f14dd02ee35c80bb0201042e35e89968203212c35e8019130203c6a2a89868177212c0768215017503b680d80db8032043205dc84b106e) (q (ReplayFast.packedGroup 6 0x2a61338311015200841f580d11c3902a6133871b1c4e048c00640a785fa387204cc56700e5020e39280e111ca449c4738837024649949a494a7005a020c10d83da80f7526c04c855100f5029629785e30bc1028e1e380de812310c409e402180421b449c08090813b1b8c10c4099824641fa010c0210e72003204bc18d069d016e02d879b29f24cac04b405b812e016c136901a80b702a402d87970eba1c340aa866a812f1e5c6f486f881270fac02d95f881231e4437987871f4a1e12047c0e12b49022e090804a804f024469b808f004e0064626821d17e60c240458a05012634ec03e83e50e8a1ae40b78d2081271e6c01340918046009e0138bf32a061914334844d0d7a3482013c027042a023c11a8d36804f022c5878d3d004e179c69885e31a6617740488d3b140a028c03580a50b9e2384305830e804f02441848d3b004e34e469e872d01162c3c3dd91630d7e142437a4091804e34e469e872d01162c3c049809102ae306c1cd4091803253e464e8091042a31345f9821d203634da049cd3d01162c3c2f385991a6102460458b0f1a7a16646988797189a3c5c459408f8116023c03e8d3b0d72348435d8bf30f2e5bc2047c08f29f234ea047c0e111ce20dc670926501e5022ea8a80772a05009e04580771a6e5404045879d004d022e06b96bf0d9e34ec0458d371322585437a84c502ca3932045cf7700f9022630b8a692db1021e5f58be8810b33c41748b80800b001408c403f800a00fa041c00502950206002903480ff0014a8e4075800a477a039c005283101c6002887480df00143d14069800a1f7a031c0050fb5017e002929e80bb00149084053800a47a2028c005240d013e29685e724c1011e1e8831f0e6214b42f3810324cd00e657881e5164900d63cd8b2c80632cb401080510f3636c41198556804301b4119854d082d007635c8d2480370064aca40139b1253645da400baa2a01f2004c0090026011c01a86ed09d213b414c85dd0042121c355800b1c16385401c829b015e37ea005c4ed0bba13a401084870062002c1b683750d561a9c00d801d0e325764b07804f0c620e742d1855b0dd21daa027c299073201c400c83bf009e06c40578278809f00642ae92d504f1002e27685dd09d2008424380310d561a9c00d801d249a05d42b9802f0e32013c3b18769067e19b4b0581750bba486c30e801b249a00bc2b9809100e20a640638331040a002c10391bd0cde051402e83a300b1013e3748409016d00be3af876708124c9200ec299003a049c09480e700721c6200dc70f0eb60de42bf81152c1605d4a28802f00361d843b48098803712342e085630036168a01ccde51c160a7470a40318d56426414c90731c960a6c0579018804302ec2438021024a04747fb922f1ecd008624390b11c6e49348778021006200e4b07808f02ea3fdc1aa837506f2416c897840b1ece421c1a386a9205a1c6415391411e5240ec2e14039890e42c471b82990ae615fc01c9087053a0a6c794902d0116014c0fb40398afe15cc2438e3705d900c62438e37053200c42b9857f00720bb484340399c6e0a6414e829b1e5240b4045924b2d96270ca034031a49a43bc71b960f011e05d47fb835506ea0de482d912f08163d9c843855d2a7d008601884870532013c2b9857f0072008471b8299053a0a6c794902d249605cc18a404f80624934877960f02ea3fdc1aa837520b6102c01cd5e3210d00d60238013001213b42ee805f006a13b4278848721b2121c85a80631ed600e48b09061009e48bc7fd406385325b1c798829d054e423481980bf104d00d627884ed0026011c2ee805f0122002426e8299006a4364887831100c63dacb638f31003209b404e90332202167409180a680c748bc7fd81d3137d017e2438092808f13b42788047006a3eda023c0130bba030c00984ed006a02b43768f9a806b121c009c00909d213b427184f1017a004c7d38fb91f863ecc01a8f41008e017c01e84831f5d011e21280911be25a2c2bd85710b221a9cadb8be513860d047c4956f1dae0a84043403589c613c47e184ed1f6613a47dc8df1017a00e401a804700bf19c434780971f1d011eb4586a717c900d601c84e309e23f0c2768fb309d23ee47e080c90bba00d4023968b090616442ca859900e600340cc8123002e3e3468a8b2f229e4cc42f48062808f19c43478f8f01122ea201ad22f1ef9004e27684e30026011c869960100d200d4482960f21e23fe402f835506ea1aac82e840b2111017eb07805f1ff100d6b0084e309da38e4064859500de582c7fc86a72bb2049c0b8924d01ca43c4105905d0d5642240fc83a715c217a401a406f9c720db435395d880d301a471c806f0d4e5134aec406f8ae61a1c09383e280d338e4353806920ba0dd4346815e80d30914b078ff92c66017ea28922f1ed1011e00984e909c602f42be8483008e436c86784252d1600f48a98671010a0002023c4dd09c613a4041401389d213b427184f109ba390c8739109010215f4b07808f008e4014344922528a248bc7ba400989d213b427184f109ba0fd400480131c863f0c8739109010215f404780470d12192c91280b0808f1c3c389956b06ea1a52009c00900be0fd427684f1018a02f406582990bba121c24690d90126440401e80750f7a1efc8f3886b23a201a4926807f216a) (ReplayFast.packedGroup 6 0x587a031c03301c20074009803b0d76239c41b803f1a8e00646858c7700bb499418d8038803b000401980e111ca449c01f8013077a481402e85d90b2200746a38d99222636a440b8d0a803b004c02e90cb0002017400985d9077a444c00e805d0b2200cc03186b91ae1018e07088e5224e1ae467a88171ad1007601f801c80bb01740318019006603844738891106e004c620807b19f9018e02e92051ec2342a02ed20500d2006402e4053878e57241d786ff064a0c8c0c187fb23da22b402980630d8e019c340406980260ef401980e111ce20dc9368131250600fc019801300c200746a3406181c2239c42588370e4a0f1c051876108f101769028033024600fc0098c7718a20f3caca4059803231da024c79f01a900fe01f8b270066001e00380dc807f481480d879f083a0d3a01ec2a32d9100ce0198d7502fe4814019847c8077191404b40338066233c6d840338002004c2ed93d11a1a00cc6a483c700261aec61083e1003231ea019cb2d002614845968c2100464642009c013001a00cc01bc05b164d00ce35d80332a2a2a72009c037002e004c070804d0d7623c40198af115062a740a780b505162cb201cc8f110ca239c42592852e2a572201bc03300ee2c9a019ca83002600e2017c0fd00a1004e00380330222004c6d886bb18421e7c2d64013806e00cc0178017002500de0198037002e2c9a01bc033022236c401b8111076a1e7c6528556806f0444acd40338066233c088920508f900ce01788cf00d6085490294c92c6100be00c811118f6005c63b88cf003248145e686bd18bd009610a808c801f555445188410d7e03fa004c00f00f20fe433a8008801f1c943a782f5001e0b3401288a302d213c4014c0fd038a0142012c2450cea0e5410a94a0801f1d3c3d39183109a085442195570729002643088432aa9000600480010ebe4c52004c00f001200043b2875f2dee4b84b7384f700761bca007c069007a1c1c382800f0d32000438d80251baa38447158e0301f20b3c970827d1c6219dc59e8123016600cc350402580d2002400087650ebe1c2437c86f30a4e0094b27860f06dd009600092e10ebe1bcc3858767001e00240128dbd081200fa012c53100d1003e01e8009006e13dc29180251bb200a400781d7286e586c30f8ddb0aca16947828a48801f00dc29380010ebe003c017828d0de500be00780251b9600a40008dd1006e148c00487050e161d9c3af81dd03b63754204803f0716098c37986ab005e3732007c029007a00946ec80011ba200dc291800909ee1d943848ddb266a003c2738415037a07742b284691baa483c16880fd029100a638397091c8e0d2c014402f850e373a014c7070091009601b852300121c1c012802f005239f4723804983661f92014c02f004a00dc2918527007a002438387050ebe1c24044860d0136097c01482ef0a3100be01280370a46149c00484f700021d943b3875f0de600ec204802f015100fe38e871b00b1009601b85230a4e002427b80010eca1c1438587670ebe097412c86f3007600fc4b481db2c9a059c00481d703b600043af86f30d7e0d5428e85230a12177424680250092048c70d8df31bea03e48a240498e361c7402486291162449c3bb8dc480931c7438d8db8807f00044e6403d890e00da01dc78305e6067a004c03f007600dc000875f0e361c7c2938487091a1bcc0048e191c6a3d943e28833007a509c469403d8002386402492b31c5d0026000875f0de6123424385270e361c7c4698565284e056c02480091c26385401e841109da5bbc2344009801213b402e8e291e2246847b2405d89da03e40e882d10fb1002607c80611c6638ac7b281d105a248ec5bf800900b901261b8936d019900fe01d80370092389429380011c1e01843af84870de6389c710809509da033401f8e1c80930124034c0370e361c7c469403b806e1c6c38f88d30076012601b8487284d00ee6ee80011ba200dc3af871b0e3e234c2b2857d1bb2019c2768527091a1bcc6ef8dd7012a3c44066887b1baa0b440e880fd00d100de00096f68067231441782ff07ea0452012c0251bae01246e64025807a00ec6fc4001815a0004139826d0e3600dc00680330162377c05780f7257e18943e3888d014e0664012806b0a36144c72040a7815e189401d824d03fa37cc0df960f1be900ce38d800d02460c4499240018e3600dc38e8e27016e06f40008dd301ee003495f802102461f0c0538809033207a401981eb07ea3a1c58e8fff1675000638d87211c4e00dc38e87070e0a1c7c13480010916388433b8699167a2c7c7ae804b166e196458940b78ebe0c0c189833a815f1c6c38f85a281531c7438d80591c39029e3b2871d0ece1d7c38d871f0e42054c0b140599cf601f47434037806e02a413782731bee0004713848b092638841128e22806f1c6c00680a90e360c4418183090e0e02bc058803702461bb408a86b1266e09ea01bc71f00420c4c181871b06121d9438e87070ece1d7c3908c8301620254091811506de09ec01b83ad25aa058402c80bf11c606d40538178816337fc1368e26815f0c44054821504f64c940918e0706aa0c242b280af0dda391416e93ff103a21ec243934b1c7502be0f98ddf00421c746418e410d7e03ec95d87bd0f8e479c446824b288a032c1f6850f09662322056c7072e11)))) (q (q (ReplayFast.packedGroup 6 0x349c4ff8004801f005c003806b042a038447388a1001600042c88037005a2bac2c48009003200e461f8b8119f633cc34d85ef0796003c8c340398012005c07088e71142002c2c88007007e319c62e821f16bd00de016800b000e000400c806d1896419401f8cde805b00e4016800b006e000201cc02d0072001c005800115c241940f28b80805b00e4016800719f500e60168015000e002c2c8854f009a0c6c01f8199007228ac6b784230e52023c6c291ad11ca18e43bf80450f5e086c29a811700de1f8409f403f800e005c0358f1501c100e60009065001500de1459065002d00b600a8043009a49cc18d80392b5d007607e8050802b002c091859b00f9002e000800b003201040168021000e000435c801d002a011c633401581c2239c00a802d0d7200fc3ce8007008e30fc2918036808f038447386b9000e057453f403f800e0004625815d003a2e32016c0e111ce00fc10a8015106e001c35c802d1896499466f402d800e00fc10a80e111ce1ae40108837005a319c9328cfa805b00fc0168007007e085435c80e111ce20dc04585d101c2239c41b812324ca0212016c0e111ce085435c8837000e00043a7808b008e03844788865187e315475f9285005a05040044041807e085400386b901c2239c41b8c5b24ca33c201fc001000e01ac1de801500420064a8a803f004e1ae462d8d6700c233c201fc74f00320384473883700820024025803f008f499402a4041800e000403583bd06120b2416089f5013e1d3c14888e30b4500fe47388912b31005628b8000800f0004003804d026e038447380151a961a6a00ac00113d2001e015803f2b1a00840268333026e1d3c0208a7d1cda005400383c700a90056a3d80148083013409b80e111ce20dc0c0403faa2a000201bc0e111e221949429519005900ce05585db00320c248658364800f0384472912702460e248d294910d7e011a000c007003200ac000801701c2239c448883700661aec01f8037168e1a0c5e240378002005c01986bb01c2239c010803f106e00dc5ab966117a500de000801700661aec01f8037178e07945a140378002005c07088e7106e1aec18d926502ba00e45a440018042000435d8443000211d401b80e100b2014c29440018d76000402093811345010600086bb006e01045ff87910da20f949d1809d07ce0caa020c0370d76000407088f110ca03bc553400180021aec01b80e111e2219447788b700b22284448851d005601a40208bf9005a4a1435f94ec8083038447788b700d2048c2ed895f0082002462a80a5004d0106020916700ae2bbc218942f004d01a62ed895f0d762b845f480a5001201048b38431010d014e41b86550636499401c88c8800300dc029862d04660002029c52300b2228444880690056165452585dd00e6014c301800900ee5094048822280ef1954a8181331d7e05da039d59d014226ea029d36f00a501a62ea8523006e0384a0185dd11ca449c9c586bf27ba387a01bc07d0a46252c2ea820d2a9e1aec5ea803711ca449ca0185dd0eea2a9a02cc8e701c201f44a5820d006f03848d44033806600641df803700321ae400b806b042a038447388370d764f8c2534033802e00cc00c805880671aec5a88bf915c2005c07088e7109620dc1a885d70032012c1df914300663092028c2d300a1018e049901a80bf3aec64240598d7603844738891106e1d3c02580150d062d42029c36f2715011e1938008807f009c0108bcb131e304c04181328003000415d403b80020e3201bc00107a900d60009136806700049f0403194ee525a00ec0011181006e010801300360a6400888f110ca239441f9127159e250c7438af528c65554ad082cf0101006e010801111ce20dc4788865159e3a1c55094ff15e9004e0108b3a8023464c73c400f844203d2004c0090b32002402d80090b42003c56580090022167c593803100261aec06c8c1480272c9458680470085004657880130022002400c805b18ed004e0008009002600743cb91370022006a00ec0110d7600645e64011801200d40198a9d00221af4580401180662a7400480110f32010c00e821d1d1a0bd428f9038803b00dc0044011803a003c5938acb0c8a54ac00840338026002401985d918c900ce00480132b7200c4008800f15950076000800900261aec35c8a9d02a22c02008c319079a2c9458680111082217c47e918922be0fe4a319529059e17a4039969302265202008c3cd002620dc42594e92302085409a801107f20aa454e83bd2dc2010a008c1e703c20c64430885d10c6210c89388b72312457ca5795292a7a0b74038400fa9f20026018801300120a6401d801d164d002600e80091a1648140074009801e00740088009240a0162008c01d007e48146a3400f803a004c01d8c1c80130f1c019872500260024ad794a7234e08541fe40098022007400492051999002601f8011001e014c01983c7063600749028a550011014e00e8c1f240a36ba007c3c70636007401980110ce2589414095c92306214442582151206217c80d9349208a4a1466684f1038a01fc007401d8002004401981370caa004c03e88c10721004601980e111e22194472912711da22fc473884b02460d54392803f0026066400e806317ee264c5f69285005a4d240e282d301fa13c4029805f1176479400881ff0306) (q (ReplayFast.packedGroup 5 0x7201dc6bb006f002401e86bf0076011c35e8036807b0f3418c86bf007a457c421886107f2006c7c0403d8d821b0c396867b007a21344218045231100f639686c30d8200ec33d8051007a010a028c319066e3aa4abe90a7106a071417c87af0236159c0384045879a0c644268851109620e4465890310be460408b946301320fe2017c02f07f100ee35f803a808300bc9e7403b8012012455040138d7e004a017c1c1005d00a63dc8843120621843ba802907f100d631c8319079a1cb41b18169038a211442188bf10c21a041fc8067005d004e004801b0eda00e400c804900062c7454d821d0de60bd4853400b80161aec0098a9100160c240098655006a011402840358d72002c0098ac50016006c0098307006a2b34005801303ca29e200fc24905a6228a005c00d0012002a00bc01b272100160028052801700ec00a802b002e01040058019009601545648acf15a22b1c31c852d003d015600c804b00160c6402a8057004600b631c801b007200b4013852d11b622ca02bc01b0032012c02b86b90d7601642f38a9f2de22c0a02cc01b15365bc457f40558032012c58e8031165e179c02b40418032012c0158041007e015458b8b3b15aa2c8c29686390e6a007e00f804280ab005c0208b3e807700ec02a405786320f34abe93cf02d605a2000c0d70001003e0078e8680ab465c000405398ca0002028c00f05f501261cd8000808f37840004045acd20002020c82d000100fe2cc800080771cf40004039801e2bba013c00f004d00de0078d288063003c57a402d801e2bca012c00f15f5008e0078af6803b003c54a401180222a0200dc7970001005e9e98000802b16840004013873a0002008c001002216845874011801e0794013400f82220002006d4f90001002e396872f163d002602d8000800f14b439787ae800b173c0044001801a00ac000920500090006005800115ea250c0108b3b15c60f1c0038001009a006c005c00f0002002c00280210f3e00ec004926306e60e64b37850900221afc472912700261c947c892430ee5003e000804d0042006402f91732326239cac6806b042a00c2005d5150009001e0918725000a0a641c48401234e13c40e2801c800b001c00280252035001600280e111ce20dc0058215009a499405c400ba036001a002c007000a2f6c35e88cf19590016005800700920012005c007009a53645a286bd119e2dc2003c007009a000400d958d1cd5001e070804d000239acac6800b21c6001c571400b8042000459d400791ce20dc02e40058c8a008c906806280031ae401b802d0016001c000800f077a16440a1817b002a34bc6918d2b0766) (ReplayFast.packedGroup 3 0x53ac00e401b803e14b431c8735005214b418c802100364c749b38aa7086e5bc4585402980065624acf401f807e0084591803900060ddc10e86b900b1003e009802100120034025803f00561cd418c8b11167600c44a1800f163a000ca9c94af1146007c29688fd11fe091cac488371086226c31f867d230204242b6813b026a03f42f9807480270034004800b159d004601580108007000c35f800b001a0124023800902d9000e00980190eda000a009c03d006a019401d80370c720c6436086c30e5a0f340149189008200bc42f88db0ace00fc0094035807600dc18c86c10d8600f48af8611006900f601d86bf0092))) (q (ReplayFast.packedGroup 2 0xcc8064011801200846e1400b80160c641e687310d761ae402c85e7002e013c32f957c80070064001400f805604e2003c02b162500160158d94800700ac007863900260084025801f000e009c58b801100060ddc014821d0a66001454c40078056007c01f86390e6a0c64010801b004a00b40039515106a) (q (ReplayFast.packedGroup 1 0x540048003000a00fc5988023166e001c005804c800b000c00c804b00420014008800f007e2c7c2968555112e20f48c0800d19b5004600880212016) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37182 : (runProg 6 (evenMask 217) (s37182,get4 s37182 0) p37182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7386 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4427,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z5258,Z1639,Z1639⟩,⟨Z2430,(R Z6410 u28 28),Z2430,Z2430⟩⟩,⟨⟨Z194,Z3665,Z7655,Z194⟩,⟨Z1023,(R (R Z4741 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u100 Z1845 100),Z5398,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2637,Z6830,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z344 7),Z3885,Z7802,(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),(R (R Z4851 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2021 71),(R Z5545 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,Z4191,Z620,Z620⟩,⟨Z1384,(R Z4968 u93 93),Z1384,Z1384⟩,⟨Z2226,Z5742,Z2226,Z2226⟩,⟨Z3256,(R Z7205 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3519,Z7532,(R u65 Z23 65)⟩,⟨Z884,Z4531,Z884,Z884⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,(R Z6542 u28 28),Z2452,Z2452⟩⟩,⟨⟨Z288,Z3735,(R (R Z7695 u28 28) u116 116),Z288⟩,⟨Z1082,(R (R Z4778 u12 12) u76 76),Z1082,Z1082⟩,⟨(R Z1897 u53 53),Z5435,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6869,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R Z4874 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2072 120),Z5598,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7002,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4251,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u84 Z1435 84),Z5010,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5797,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3306 126),(R Z7248 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7572,(R u1 Z41 1)⟩,⟨Z910,Z4591,Z910,Z910⟩,⟨(R Z1738 u36 36),(R Z5332 u93 93),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2522 57),(R Z6682 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3793,(R Z7734 u28 28),(R u7 Z309 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1940 54),Z5473,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2842,Z6896,Z2842,Z2842⟩⟩,⟨⟨Z472,(R (R Z4024 u12 12) u76 76),Z472,Z472⟩,⟨Z1317,(R (R Z4903 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u121 Z2119 121),Z5618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7048,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4311,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1553,Z5046,Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z5855,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R Z7285 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,Z7617,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4651,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1776,Z5366,Z1776,Z1776⟩,⟨(R u54 Z2572 54),Z6773,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R Z7758 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z5511 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),(R Z6922 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z514 u12 12),Z4059,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1361,Z4943,Z1361,Z1361⟩,⟨(R u108 Z2177 108),Z5711,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),(R Z7131 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z768 16),Z4367,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1588,Z5216,Z1588,Z1588⟩,⟨Z2403,Z6030,Z2403,Z2403⟩,⟨Z3412,Z7347,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7495,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u80 80),Z5266,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2437,(R Z6454 u28 28),Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,Z7668,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z4746 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1851 100),Z5417,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3975 u12 12) u76 76),Z7826,(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4857 u12 12) u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,(R Z5559 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z6979,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,(R Z4200 u93 93),Z629,Z629⟩,⟨Z1389,(R Z4973 u93 93),Z1389,Z1389⟩,⟨Z2234,Z5762,Z2234,Z2234⟩,⟨(R Z3260 u125 125),Z7210,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,Z7540,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4548,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z5302,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6570,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z292,Z3750,Z7700,Z292⟩,⟨(R u54 Z1089 54),(R (R Z4784 u12 12) u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1905 117),Z5441,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),Z6882,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4000 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z4878 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2076 120),Z5602,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3021 57),Z7016,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z686,(R Z4258 u93 93),Z686,Z686⟩,⟨Z1464,Z5016,Z1464,Z1464⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3320,(R Z7254 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7589 u28 28),(R u1 Z45 1)⟩,⟨Z935,Z4602,Z935,Z935⟩,⟨Z1746,(R Z5339 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6717,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3800,(R (R Z7739 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),(R (R Z4804 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1954,Z5480,Z1954,Z1954⟩,⟨(R (R Z2849 u53 53) u56 56),Z6901,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z484,(R (R Z4028 u12 12) u76 76),Z484,Z484⟩,⟨Z1331,Z4924,Z1331,Z1331⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7057,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4325,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z5197,Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z5958,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3627,(R Z7625 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z4686,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1787 u36 36),Z5375,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6798,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R (R Z7766 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z5515 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2912 120),Z6929,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,⟨Z1368,Z4947,Z1368,Z1368⟩,⟨Z2204,Z5717,Z2204,Z2204⟩,⟨(R u126 Z3209 126),Z7153,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),(R Z4386 u93 93),(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨(R Z1600 u93 93),(R Z5225 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2409,Z6150,Z2409,Z2409⟩,⟨Z3424,(R Z7356 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7513,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4447,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5275,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z6498,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,Z7675,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4769 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5422 u93 93),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z387,(R (R Z3985 u12 12) u76 76),Z7834,Z387⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4862 u12 12) u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5567 u93 93),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2957 121),Z6986,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨Z1393,Z4982,Z1393,Z1393⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5773,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7224,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R Z7550 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4561,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z5314,Z1712,Z1712⟩,⟨(R u108 Z2491 108),(R Z6594 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z296,Z3758,Z7712,Z296⟩,⟨Z1104,(R (R Z4789 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1919,Z5456,Z1919,Z1919⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6888,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4012 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1282 u93 93),(R (R Z4884 u12 12) u76 76),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2091 57),Z5608,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3031 57),Z7021,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z699 u80 80),Z4272,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5023,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5826,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,Z7272,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7594 u28 28),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z4623,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1752 100),Z5344,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6742,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3823,(R Z7748 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z4808 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5487,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6908,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4042 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1339,Z4930,Z1339,Z1339⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7083,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4338,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,Z5202,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5986,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z7335,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7638,Z141⟩,⟨(R u84 Z1010 84),Z4692,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z5384,Z1791,Z1791⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z3864,Z7777,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u71 Z1174 71),(R (R Z4830 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z5532 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6959,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4090,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,Z4955,Z1373,Z1373⟩,⟨(R u108 Z2217 108),Z5725,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7161 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z811,(R Z4395 u93 93),Z811,Z811⟩,⟨Z1604,Z5236,Z1604,Z1604⟩,⟨Z2415,Z6214,Z2415,Z2415⟩,⟨Z3430,Z7364,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7524 u28 28),(R u65 Z19 65)⟩,⟨Z871,Z4521,Z871,Z871⟩,⟨(R u1 Z1678 1),Z5283,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2448,Z6522,Z2448,Z2448⟩⟩,⟨⟨Z269,Z3716,(R Z7690 u28 28),Z269⟩,⟨Z1076,(R (R Z4774 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1873,(R Z5429 u93 93),Z1873,Z1873⟩,⟨(R Z2663 u116 116),Z6853,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3989 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z4868 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z5576 u93 93),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6995 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z652,Z4232,Z652,Z652⟩,⟨(R u84 Z1425 84),Z5002,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5790,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 Z3302 126),Z7233,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7555 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z4583,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,Z5322,Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6634,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3763,Z7720,(R u7 Z304 7)⟩,⟨Z1113,(R (R Z4793 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1931,Z5462,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6892,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z459,(R (R Z4019 u12 12) u76 76),Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4892 u12 12) u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z5612,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),Z7035,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z703,Z4291,Z703,Z703⟩,⟨(R u126 Z1544 126),Z5036,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,Z7606,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),Z4643,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1757,Z5351,Z1757,Z1757⟩,⟨Z2564,Z6758,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R Z7753 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z5498,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2859 120),Z6916,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4047 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1355,Z4937,Z1355,Z1355⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5652,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3103 108),Z7107,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z748 71),Z4348,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1578,Z5211,Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z6002,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7340,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3649,(R (R Z7650 u28 28) u116 116),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4736 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u100 Z1797 100),Z5392,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2625,Z6821,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z340 7),Z3880,Z7784,(R u7 Z340 7)⟩,⟨Z1196,(R (R Z4836 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u71 Z2013 71),(R Z5537 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6968,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z545,Z4100,Z545,Z545⟩,⟨Z1377,Z4960,Z1377,Z1377⟩,⟨(R u108 Z2222 108),Z5733,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3246,(R Z7178 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z823 1),(R Z4415 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5240,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6370,Z2425,Z2425⟩,⟨Z3446,Z7378,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7387,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4431,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1653 u80 80),Z5259,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2431,Z6414,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R Z7658 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R (R Z4743 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5402,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2639,Z6831,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z361 71),Z3886,Z7818,(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4852 u12 12) u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2022 71),(R Z5550 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6973,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,Z4195,Z621,Z621⟩,⟨Z1385,(R Z4969 u93 93),Z1385,Z1385⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨Z3257,Z7206,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,Z7533,(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z4532,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,(R Z6550 u28 28),Z2453,Z2453⟩⟩,⟨⟨Z289,Z3737,Z7697,Z289⟩,⟨(R u54 Z1083 54),(R (R Z4779 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1899,Z5436,Z1899,Z1899⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6871,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R (R Z4875 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5599,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3018,Z7003,Z3018,Z3018⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4252,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),Z5011,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5806,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3317,(R Z7249 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z915,Z4592,Z915,Z915⟩,⟨(R u100 Z1739 100),(R Z5333 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),Z6686,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3794,(R Z7735 u28 28),(R u7 Z310 7)⟩,⟨(R Z1125 u118 118),(R (R Z4800 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1943 54),Z5474,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2843,Z6898,Z2843,Z2843⟩⟩,⟨⟨Z473,(R (R Z4025 u12 12) u76 76),Z473,Z473⟩,⟨Z1320,Z4921,Z1320,Z1320⟩,⟨(R u121 Z2121 121),Z5624,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),Z7054,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4314 u93 93),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1554,Z5050,Z1554,Z1554⟩,⟨(R Z2345 u125 125),Z5856,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z7286,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3618,Z7618,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z4667,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1777,Z5368,Z1777,Z1777⟩,⟨(R u54 Z2573 54),Z6794,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R Z7760 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5512 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2865 117),Z6923,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z515 u12 12),Z4062,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),Z4944,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,Z5712,Z2187,Z2187⟩,⟨(R u126 Z3203 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z773 16),(R Z4371 u93 93),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1589,Z5221,Z1589,Z1589⟩,⟨Z2404,(R Z6062 u28 28),Z2404,Z2404⟩,⟨Z3413,Z7348,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3473,Z7501,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1657 u80 80),Z5267,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2438,Z6466,Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3692,(R Z7671 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z4749 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5418 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2656,(R Z6840 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3976 u12 12) u76 76),(R Z7830 u116 116),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z4858 u12 12) u76 76),Z1222,Z1222⟩,⟨Z2032,(R Z5560 u93 93),Z2032,Z2032⟩,⟨(R u121 Z2953 121),(R Z6980 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,Z4203,Z632,Z632⟩,⟨Z1390,(R Z4978 u93 93),Z1390,Z1390⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R Z3261 u125 125),(R Z7217 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7541,(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4549,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),Z5306,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2481 108),Z6574,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z293,Z3754,(R Z7703 u116 116),Z293⟩,⟨(R u54 Z1092 54),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u117 Z1909 117),Z5442,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),Z6884,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4006 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z4881 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7017,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z687,(R Z4259 u93 93),Z687,Z687⟩,⟨(R (R Z1469 u30 30) u61 61),Z5019,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,(R (R Z7255 u28 28) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7590 u28 28),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4618,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1749 100),Z5341,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6720,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3818,(R Z7740 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z4805 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1957,Z5481,Z1957,Z1957⟩,⟨(R Z2850 u56 56),Z6903,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z485,(R (R Z4030 u12 12) u76 76),Z485,Z485⟩,⟨Z1336,Z4926,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z5632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),(R Z7058 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4327,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,Z5198,Z1559,Z1559⟩,⟨(R u126 Z2380 126),Z5966,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7326,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,Z7635,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z4687,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1788 u36 36),Z5381,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6800,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z3861,Z7771,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z4827 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R Z5516 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2913 120),(R Z6930 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z532,Z4087,Z532,Z532⟩,⟨Z1369,Z4951,Z1369,Z1369⟩,⟨Z2207,Z5720,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7157,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R Z4387 u93 93),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨(R Z1601 u93 93),(R Z5226 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2411,Z6158,Z2411,Z2411⟩,⟨Z3425,(R Z7357 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7516,(R u1 Z16 1)⟩,⟨Z859,Z4467,Z859,Z859⟩,⟨(R u1 Z1666 1),Z5276,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2443,Z6502,Z2443,Z2443⟩⟩,⟨⟨Z247,Z3710,(R Z7676 u116 116),Z247⟩,⟨(R u117 Z1056 117),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5424 u93 93),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2660 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3986 u12 12) u76 76),(R Z7835 u116 116),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4863 u12 12) u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5571 u93 93),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4221,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1421,Z4983,Z1421,Z1421⟩,⟨(R u108 Z2271 108),Z5778,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3293 126),(R Z7228 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7551,(R u65 Z34 65)⟩,⟨(R u84 Z902 84),Z4563,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1717,Z5316,Z1717,Z1717⟩,⟨(R u108 Z2497 108),Z6602,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z297,Z3759,Z7713,Z297⟩,⟨Z1105,(R (R Z4790 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6889,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z446,(R (R Z4014 u12 12) u76 76),Z446,Z446⟩,⟨Z1288,(R (R Z4887 u12 12) u76 76),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7024,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z700 u80 80),Z4275,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1539 126),Z5029,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2323,Z5827,Z2323,Z2323⟩,⟨Z3328,Z7273,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R (R Z7595 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z943,Z4624,Z943,Z943⟩,⟨(R u100 Z1753 100),Z5345,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6750,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3824,(R Z7749 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z4811 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u118 118),Z5488,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6910,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4043 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1340,Z4931,Z1340,Z1340⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5642,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7084,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4340,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1572,Z5207,Z1572,Z1572⟩,⟨(R u126 Z2388 126),(R Z5990 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z7336,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3644,(R Z7645 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z4732,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1793 100),Z5389,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,Z6812,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3866,(R Z7780 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z4831 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z5533 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6961 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4091,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1374,Z4957,Z1374,Z1374⟩,⟨(R u108 Z2219 108),Z5726,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7162,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4399 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u93 93),Z5237,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2418,(R Z6226 u116 116),Z2418,Z2418⟩,⟨Z3441,Z7367,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7525 u28 28),(R u65 Z20 65)⟩,⟨Z873,Z4523,Z873,Z873⟩,⟨Z1680,Z5285,Z1680,Z1680⟩,⟨Z2449,(R Z6526 u116 116),Z2449,Z2449⟩⟩,⟨⟨Z270,Z3719,(R Z7691 u28 28),Z270⟩,⟨Z1077,(R (R Z4775 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1876,Z5432,Z1876,Z1876⟩,⟨(R Z2664 u116 116),Z6857,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3990 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z4869 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2067 100),(R Z5579 u93 93),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 Z653 16),Z4246,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1427,Z5005,Z1427,Z1427⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5791,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3303 126),Z7241,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,Z7556,(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z4584,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1734 u36 36),Z5326,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2515 57),(R Z6646 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3764,(R Z7721 u116 116),(R u7 Z305 7)⟩,⟨Z1114,(R (R Z4794 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u54 Z1934 54),Z5463,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6893,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z460,(R (R Z4020 u12 12) u76 76),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4893 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2112 121),Z5615,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),(R Z7036 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z704 u80 80),Z4294,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1545 126),Z5037,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z5842,Z2336,Z2336⟩,⟨Z3341,Z7280,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7612,(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z4644,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1758,Z5363,Z1758,Z1758⟩,⟨(R u54 Z2566 54),Z6759,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),Z5502,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2860 120),Z6918,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z493,(R (R Z4048 u12 12) u76 76),Z493,Z493⟩,⟨Z1358,(R Z4938 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2163 108),Z5708,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3107 108),Z7112,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z749 71),Z4350,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5212,Z1584,Z1584⟩,⟨(R u126 Z2394 126),Z6006,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,(R Z7341 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3651,Z7652,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u100 Z1799 100),Z5395,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2626,Z6823,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z341 7),Z3881,(R Z7785 u116 116),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R (R Z4837 u12 12) u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5541 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z6969 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,⟨Z1378,Z4961,Z1378,Z1378⟩,⟨(R u108 Z2223 108),Z5736,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3247,Z7182,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z825 1),(R Z4418 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,Z5242,Z1633,Z1633⟩,⟨Z2426,Z6374,Z2426,Z2426⟩,⟨Z3447,Z7382,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7391,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4432,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,Z5260,Z1654,Z1654⟩,⟨Z2433,Z6426,Z2433,Z2433⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,Z7661,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R (R Z4744 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u100 Z1848 100),Z5407,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,Z6833,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3895 u12 12) u76 76),Z7820,(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),(R (R Z4853 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),(R Z5552 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z623,Z4196,Z623,Z623⟩,⟨Z1386,(R Z4970 u93 93),Z1386,Z1386⟩,⟨Z2232,Z5746,Z2232,Z2232⟩,⟨(R Z3258 u125 125),Z7208,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3522,Z7534,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4546,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5297,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z6558 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z290,Z3739,Z7698,Z290⟩,⟨(R u54 Z1086 54),(R (R Z4782 u12 12) u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u117 Z1900 117),Z5437,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6872 u116 116),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3998 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R Z4876 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2074 100),Z5600,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3019 57),Z7006,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z683,Z4254,Z683,Z683⟩,⟨(R Z1443 u76 76),Z5014,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2295,Z5810,Z2295,Z2295⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,Z7582,(R u1 Z43 1)⟩,⟨Z917,Z4595,Z917,Z917⟩,⟨(R u100 Z1740 100),(R Z5334 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6710 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z313 7),Z3795,(R Z7736 u28 28),(R u7 Z313 7)⟩,⟨(R Z1126 u118 118),(R (R Z4802 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1951,Z5475,Z1951,Z1951⟩,⟨(R (R Z2846 u53 53) u56 56),(R Z6899 u116 116),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨Z476,(R (R Z4026 u12 12) u76 76),Z476,Z476⟩,⟨Z1322,Z4922,Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5625,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),Z7055,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4315 u93 93),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1555,(R Z5194 u93 93),Z1555,Z1555⟩,⟨(R Z2346 u125 125),Z5862,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7308,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,Z7620,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z4671,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1779,Z5371,Z1779,Z1779⟩,⟨Z2576,Z6795,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R (R Z7761 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z5513 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2866 117),Z6925,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4067 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),Z4945,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨(R u126 Z3205 126),Z7139,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z774 16),(R Z4379 u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1597,(R Z5222 u93 93),Z1597,Z1597⟩,⟨Z2406,Z6074,Z2406,Z2406⟩,⟨Z3417,(R Z7353 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,Z7503,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4443,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1658 u80 80),Z5270,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2439,Z6470,Z2439,Z2439⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,Z7672,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1048 u53 53),(R (R Z4750 u12 12) u76 76),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5420 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2657,(R Z6841 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3982 u12 12) u76 76),Z7831,(R u71 Z370 71)⟩,⟨(R u120 Z1223 120),(R (R Z4860 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2052 u36 36),(R Z5564 u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),Z6981,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,Z4212,Z638,Z638⟩,⟨Z1391,Z4980,Z1391,Z1391⟩,⟨Z2241,Z5769,Z2241,Z2241⟩,⟨(R Z3263 u125 125),Z7221,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7546,(R u65 Z31 65)⟩,⟨Z897,Z4551,Z897,Z897⟩,⟨(R u65 Z1704 65),Z5312,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2485 108),Z6578,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z294,Z3756,Z7706,Z294⟩,⟨(R u54 Z1095 54),(R (R Z4786 u12 12) u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u117 Z1911 117),Z5454,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z6885,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4008 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z4882 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7019,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z695,Z4263,Z695,Z695⟩,⟨(R (R Z1470 u30 30) u61 61),Z5021,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5822,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z7259,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4619,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1750 100),Z5342,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2547 121),(R Z6721 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3821,(R Z7742 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z5482,Z1959,Z1959⟩,⟨(R Z2851 u53 53),Z6905,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z486,(R (R Z4031 u12 12) u76 76),Z486,Z486⟩,⟨Z1337,Z4927,Z1337,Z1337⟩,⟨Z2131,Z5633,Z2131,Z2131⟩,⟨Z3069,Z7059,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z722 7),Z4330,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,Z5200,Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z5974,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,Z7636,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z4688,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1789 u36 36),Z5382,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2611 u118 118),Z6801,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z334,Z3862,(R Z7774 u116 116),Z334⟩,⟨(R u71 Z1171 71),(R (R Z4828 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5519 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2914 120),Z6931,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z535,Z4088,Z535,Z535⟩,⟨Z1370,(R Z4952 u93 93),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z5723,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z782 16),(R Z4391 u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1602 u93 93),(R Z5227 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2412,(R Z6194 u28 28),Z2412,Z2412⟩,⟨Z3427,(R Z7359 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,Z7517,(R u1 Z17 1)⟩,⟨Z864,Z4515,Z864,Z864⟩,⟨(R u1 Z1672 1),Z5277,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,Z6506,Z2444,Z2444⟩⟩,⟨⟨Z267,Z3713,Z7677,Z267⟩,⟨(R u117 Z1062 117),(R (R Z4771 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5425 u93 93),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2661 u116 116),Z6849,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3987 u12 12) u76 76),Z7836,(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),(R (R Z4866 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u100 Z2057 100),(R Z5572 u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4227,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1422 84),Z4984,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5782,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u126 Z3294 126),Z7231,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7552,Z35⟩,⟨(R u84 Z903 84),Z4564,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1720,Z5320,Z1720,Z1720⟩,⟨(R Z2504 u80 80),Z6618,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨Z298,Z3760,Z7717,Z298⟩,⟨Z1108,(R (R Z4791 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z450,(R (R Z4016 u12 12) u76 76),Z450,Z450⟩,⟨Z1296,(R (R Z4888 u12 12) u76 76),Z1296,Z1296⟩,⟨(R u57 Z2097 57),Z5610,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R Z7025 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z701 u80 80),Z4279,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1541 126),Z5030,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨Z3333,Z7275,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z4625,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1754 100),Z5346,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,Z6753,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z4812 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),Z5489,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6911,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4044 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,Z4932,Z1341,Z1341⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5645,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4341,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1574,(R Z5208 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z5994,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7337,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3645,(R Z7646 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1017 84),(R (R Z4734 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1794 100),Z5390,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,Z6815,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z3868,Z7781,(R u7 Z338 7)⟩,⟨Z1182,(R (R Z4832 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z5534 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6964,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z543 u76 76),Z4093,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1375,Z4958,Z1375,Z1375⟩,⟨(R u108 Z2220 108),Z5730,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7166,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4400 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5238,Z1606,Z1606⟩,⟨Z2420,(R Z6286 u116 116),Z2420,Z2420⟩,⟨Z3443,Z7371,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7526 u28 28),(R u65 Z21 65)⟩,⟨Z882,Z4525,Z882,Z882⟩,⟨(R u65 Z1689 65),Z5286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,(R Z6534 u28 28),Z2450,Z2450⟩⟩,⟨⟨Z271,Z3722,(R Z7692 u28 28),Z271⟩,⟨Z1079,(R (R Z4776 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1893,Z5433,Z1893,Z1893⟩,⟨Z2665,Z6863,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3992 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z4870 u12 12) u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z5580 u93 93),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4247,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u84 Z1429 84),Z5006,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2280 108),Z5795,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7242,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,Z7558,(R u1 Z39 1)⟩,⟨Z908,Z4587,Z908,Z908⟩,⟨(R Z1735 u36 36),(R Z5327 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2516 57),Z6654,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3787,Z7722,(R u7 Z306 7)⟩,⟨Z1116,(R (R Z4797 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u54 Z1936 54),Z5468,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6894,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4022 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4896 u12 12) u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z7037,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,Z4307,Z705,Z705⟩,⟨(R u126 Z1546 126),Z5041,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z5845,Z2339,Z2339⟩,⟨Z3351,(R Z7281 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7613,Z87⟩,⟨(R u84 Z952 84),Z4647,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,Z5364,Z1763,Z1763⟩,⟨(R u54 Z2567 54),Z6761,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R Z7756 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u117 Z2862 117),Z6919,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,⟨Z1359,Z4939,Z1359,Z1359⟩,⟨(R u108 Z2166 108),Z5709,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3119 u116 116),Z7122,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z751 71),Z4363,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5214,Z1585,Z1585⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3388,Z7342,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3661,Z7653,(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4738 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1808,Z5396,Z1808,Z1808⟩,⟨Z2629,Z6824,Z2629,Z2629⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z3882,Z7786,(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4849 u12 12) u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R Z5543 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6970,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,⟨Z1379,Z4965,Z1379,Z1379⟩,⟨(R u108 Z2224 108),Z5737,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3254,Z7183,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z827 1),(R Z4419 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,Z5245,Z1634,Z1634⟩,⟨Z2427,Z6378,Z2427,Z2427⟩,⟨Z3451,Z7383,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4435,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1655 u80 80),Z5261,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,(R Z6442 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,Z7667,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R Z4745 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5411,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2652,Z6834,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3974 u12 12) u76 76),Z7822,(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R (R Z4854 u12 12) u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2024,(R Z5558 u93 93),Z2024,Z2024⟩,⟨(R u121 Z2951 121),Z6976,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R Z4199 u93 93),Z625,Z625⟩,⟨Z1388,(R Z4971 u93 93),Z1388,Z1388⟩,⟨Z2233,Z5752,Z2233,Z2233⟩,⟨(R Z3259 u125 125),Z7209,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z7537 u116 116),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),Z4547,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5301,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u16 Z2463 16),(R (R Z6562 u28 28) u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨Z291,Z3741,Z7699,Z291⟩,⟨Z1088,(R (R Z4783 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5438,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z6873,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3999 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z4877 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5601,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u57 Z3020 57),(R Z7007 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z684,Z4255,Z684,Z684⟩,⟨Z1461,Z5015,Z1461,Z1461⟩,⟨Z2308,Z5816,Z2308,Z2308⟩,⟨Z3319,(R Z7252 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨Z932,Z4596,Z932,Z932⟩,⟨(R u100 Z1741 100),(R Z5335 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3799,(R Z7738 u28 28),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R (R Z4803 u12 12) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1952,Z5476,Z1952,Z1952⟩,⟨(R (R Z2848 u53 53) u56 56),Z6900,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z483,(R (R Z4027 u12 12) u76 76),Z483,Z483⟩,⟨Z1328,(R Z4923 u93 93),Z1328,Z1328⟩,⟨(R u121 Z2125 121),Z5626,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7056,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4319,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,Z5195,Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z5868,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,Z7622,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z4672,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,Z5372,Z1782,Z1782⟩,⟨(R u54 Z2579 54),(R Z6796 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R Z7762 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z5514 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,Z6926,Z2869,Z2869⟩⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,⟨(R Z1365 u28 28),Z4946,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2202,Z5716,Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z7152,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4383 u93 93),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1598,(R Z5224 u93 93),Z1598,Z1598⟩,⟨Z2407,(R Z6130 u28 28),Z2407,Z2407⟩,⟨Z3422,(R Z7354 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7506,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4444,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2440,(R Z6494 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,Z7673,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4768 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1857 100),(R Z5421 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2658,(R Z6842 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z3984 u12 12) u76 76),(R Z7832 u116 116),(R Z386 u80 80)⟩,⟨(R u120 Z1224 120),(R (R Z4861 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5566 u93 93),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4213,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1392,Z4981,Z1392,Z1392⟩,⟨(R u108 Z2269 108),Z5772,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3291 126),Z7222,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7547,(R u65 Z32 65)⟩,⟨Z899,Z4555,Z899,Z899⟩,⟨Z1706,(R Z5313 u93 93),Z1706,Z1706⟩,⟨(R u108 Z2486 108),Z6590,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z295,Z3757,Z7707,Z295⟩,⟨Z1103,(R (R Z4788 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5455,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6887,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z436,(R (R Z4010 u12 12) u76 76),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z4883 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5607,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),(R Z7020 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z696,Z4271,Z696,Z696⟩,⟨(R (R Z1471 u30 30) u61 61),Z5022,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5823,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4620,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1751 100),Z5343,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3822,(R Z7743 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z4807 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5483,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6907 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4032 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1338,Z4929,Z1338,Z1338⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨Z3071,Z7062,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),Z4334,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,Z5201,Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z5982,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z7333 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,Z7637,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z4691,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1790 u36 36),Z5383,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6803,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z3863,Z7776,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z4829 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z5520 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2924 120),Z6953,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z538,Z4089,Z538,Z538⟩,⟨Z1372,Z4953,Z1372,Z1372⟩,⟨(R Z2212 u44 44),Z5724,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,Z7160,Z3231,Z3231⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R Z4393 u93 93),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨(R Z1603 u93 93),(R Z5234 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2413,Z6210,Z2413,Z2413⟩,⟨Z3428,(R (R Z7360 u28 28) u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7523 u28 28),(R u1 Z18 1)⟩,⟨Z869,Z4516,Z869,Z869⟩,⟨(R u1 Z1675 1),Z5279,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2446,Z6510,Z2446,Z2446⟩⟩,⟨⟨Z268,Z3715,Z7679,Z268⟩,⟨(R Z1070 u93 93),(R (R Z4773 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z6850,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3988 u12 12) u76 76),(R Z7852 u116 116),(R u1 Z396 1)⟩,⟨Z1235,(R (R Z4867 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u120 Z2059 120),(R Z5575 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4231,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1424,Z4990,Z1424,Z1424⟩,⟨(R u108 Z2274 108),Z5789,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7232,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7554,(R u1 Z36 1)⟩,⟨(R u84 Z904 84),Z4567,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z5321,Z1729,Z1729⟩,⟨Z2507,Z6630,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),Z3762,Z7718,(R u7 Z302 7)⟩,⟨Z1110,(R (R Z4792 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1928,Z5459,Z1928,Z1928⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6891 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z457,(R (R Z4018 u12 12) u76 76),Z457,Z457⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4889 u12 12) u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z5611,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z702 u80 80),Z4283,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1542 126),Z5035,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨Z3337,Z7277,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,Z7599,(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z4627,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z5347,Z1755,Z1755⟩,⟨Z2563,(R Z6754 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z3830,(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),Z5493,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2856 120),Z6912,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z491,(R (R Z4046 u12 12) u76 76),Z491,Z491⟩,⟨Z1352,Z4936,Z1352,Z1352⟩,⟨(R (R Z2161 u46 46) u58 58),Z5646,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7101,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4347,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1577,Z5209,Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z5998,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3647,(R Z7647 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4735 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u100 Z1796 100),Z5391,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2623,(R Z6819 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z3875,Z7782,(R u16 (R u7 Z339 7) 16)⟩,⟨Z1184,(R (R Z4833 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z5535 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6965,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z544 u76 76),Z4099,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1376,Z4959,Z1376,Z1376⟩,⟨(R u108 Z2221 108),Z5732,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7175,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z821 1),(R Z4402 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u16 Z1614 16),Z5239,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2423,(R Z6362 u28 28),Z2423,Z2423⟩,⟨Z3445,Z7377,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7529 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z883,Z4527,Z883,Z883⟩,⟨(R u65 Z1692 65),Z5287,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,(R Z6538 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z287,Z3733,(R Z7694 u28 28),Z287⟩,⟨(R u54 Z1080 54),(R (R Z4777 u12 12) u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1894 u53 53),Z5434,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,Z6866,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3994 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z4871 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2070 120),(R Z5586 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z657,Z4248,Z657,Z657⟩,⟨(R u84 Z1431 84),Z5007,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5796,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7243,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨Z909,Z4590,Z909,Z909⟩,⟨(R Z1736 u36 36),(R Z5329 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2521 57),Z6662,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3789,Z7724,(R u7 Z308 7)⟩,⟨Z1119,(R (R Z4798 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1937,Z5472,Z1937,Z1937⟩,⟨Z2825,Z6895,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4023 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1315,(R (R Z4897 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u121 Z2117 121),Z5617,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7043 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4310,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1547 u93 93),Z5042,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2342 u125 125),Z5846,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z7282,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7615,Z88⟩,⟨Z969,Z4648,Z969,Z969⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2570,(R Z6769 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z327 71),Z3839,(R (R Z7757 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5510 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),Z6920,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨Z1360,Z4941,Z1360,Z1360⟩,⟨(R u108 Z2175 108),Z5710,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3200 126),(R Z7128 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z754 u80 80),Z4366,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1586,Z5215,Z1586,Z1586⟩,⟨Z2402,(R Z6022 u116 116),Z2402,Z2402⟩,⟨Z3390,Z7346,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3663,Z7654,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4740 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1817,Z5397,Z1817,Z1817⟩,⟨Z2632,(R Z6827 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z3883,(R Z7789 u116 116),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4850 u12 12) u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),(R Z5544 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6971,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4120,Z615,Z615⟩,⟨Z1381,(R Z4966 u93 93),Z1381,Z1381⟩,⟨(R u108 Z2225 108),Z5741,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3255,Z7204,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z828 1),Z4425,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1637,Z5246,Z1637,Z1637⟩,⟨Z2428,(R Z6394 u116 116),Z2428,Z2428⟩,⟨Z3452,Z7385,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37182 ok37182)
