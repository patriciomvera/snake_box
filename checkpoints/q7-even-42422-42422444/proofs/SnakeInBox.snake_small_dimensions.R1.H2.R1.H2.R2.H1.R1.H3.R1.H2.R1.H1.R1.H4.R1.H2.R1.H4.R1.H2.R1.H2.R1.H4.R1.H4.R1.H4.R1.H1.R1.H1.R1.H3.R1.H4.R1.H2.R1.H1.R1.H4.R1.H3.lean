import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s24800 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953610063926) (lf 286725) (lf 286725)) (node (lf 2040001) (lf 9372062987713613070400) (lf 2040001) (lf 2040001)) (node (lf 15772442787) (lf 675616912335618060) (lf 15772442787) (lf 15772442787)) (lf 3473729)) (node (node (lf 5570224147) (lf 139653681234026) (lf 5570224147) (lf 5570224147)) (node (lf 1153027620231151776) (lf 9372063008604333998182) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941677) (lf 8781587010278994346006) (lf 1941677) (lf 1941677)) (lf 3473791)) (node (node (lf 120409073868947) (lf 981890283963154484) (lf 120409073868947) (lf 120409073868947)) (node (lf 14698537163) (lf 138000118136868) (lf 14698537163) (lf 14698537163)) (lf 8121147479) (lf 1035945571099918422)) (node (node (lf 1351106279510458404) (lf 981890284365807674) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441748167) (lf 82466593488904) (lf 119311441748167) (lf 119311441748167)) (lf 3219847) (lf 1008923974476415000))) (node (node (node (lf 7158066364012550996100) (lf 15033958464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224227824150619963546) (lf 8634112164368642523208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219110) (lf 7969669061156398088212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539285)) (node (node (lf 83572884127876) (lf 7084387488397454164012) (lf 83572884127876) (lf 83572884127876)) (node (lf 4899512387) (lf 16844636168) (lf 4899512387) (lf 4899512387)) (node (lf 140203773485263) (lf 1071961172301299748) (lf 140203773485263) (lf 140203773485263)) (lf 11543863340)) (node (node (lf 123708011454623) (lf 9372026952319524274228) (lf 123708011454623) (lf 123708011454623)) (node (lf 114362766885004) (lf 138001863180336) (lf 114362766885004) (lf 114362766885004)) (lf 9372063017957162926262) (lf 109961363914776)) (node (node (lf 62126769446957) (lf 1117012566838542394) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106505241) (lf 891800691847462920) (lf 48934106505241) (lf 48934106505241)) (lf 3162391) (lf 8634103130781108699160))) (node (node (node (lf 1269899) (lf 14631485526) (lf 1269899) (lf 1269899)) (node (lf 1432213954964701238) (lf 9371999949413457674326) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 2040039) (lf 972858889278455828) (lf 2040039) (lf 2040039)) (lf 3391851)) (node (node (lf 6715326495144419672198) (lf 1008923975818592300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 127008023060679) (lf 138003205521416) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194321) (lf 972885277557686320) (lf 16175194321) (lf 16175194321)) (lf 15704580202)) (node (node (lf 55528894275589) (lf 9150449851752004452406) (lf 55528894275589) (lf 55528894275589)) (node (lf 15101206729) (lf 1130534361105285182) (lf 15101206729) (lf 15101206729)) (lf 2105589) (lf 8633850929201975492632)) (node (node (lf 12550824099) (lf 8633977051981774651456) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 104457765781512) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227943) (lf 109962706092076))) (node (node (node (lf 927837191354269830) (lf 15436873830) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 9371810785588751548590) (lf 1117024663613931632) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 131407411962027) (lf 7231844335302459260950) (lf 131407411962027) (lf 131407411962027)) (lf 3473779)) (node (node (lf 10330573015638421454868) (lf 9371999926323713490988) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166948361) (lf 137998641790996) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7674737355146901635140) (lf 2023651) (lf 2023651)) (lf 1035927978913873974)) (node (node (lf 102816082665643) (lf 1117012566570106934) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973368901) (lf 675621309442588680) (lf 5973368901) (lf 5973368901)) (lf 1153061709118554302) (lf 8855274908481676066840)) (node (node (lf 65424633159703) (lf 1117012567241195584) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859683) (lf 107758448312328) (lf 1859683) (lf 1859683)) (lf 3359031) (lf 15033860148)))) (node (node (node (node (lf 1138821) (lf 109963645616186) (lf 1138821) (lf 1138821)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 195719848542276) (lf 720652909414711308) (lf 195719848542276) (lf 195719848542276)) (lf 3211591)) (node (node (lf 14161191059) (lf 6715425585324827770924) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 134699569741832) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 882793492458635296) (lf 69826572574823) (lf 69826572574823)) (lf 774702708119928856)) (node (node (lf 981886983751221386) (lf 8855301945472603127860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15772377291) (lf 138000118136870) (lf 15772377291) (lf 15772377291)) (lf 8523800631) (lf 15034171531)) (node (node (lf 103915460059277) (lf 9150449853951027707962) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804250415255) (lf 909809593067159560) (lf 135804250415255) (lf 135804250415255)) (lf 3285391) (lf 9150548914451132366872))) (node (node (node (lf 1409392645) (lf 131954281152576) (lf 1409392645) (lf 1409392645)) (node (lf 12685107381) (lf 8855491107652069310536) (lf 12685107381) (lf 12685107381)) (node (lf 16577847527) (lf 7305631310497920057364) (lf 16577847527) (lf 16577847527)) (lf 3342687)) (node (node (lf 98966248267908) (lf 9371783753541599313964) (lf 98966248267908) (lf 98966248267908)) (node (lf 13490495683) (lf 16844718088) (lf 13490495683) (lf 13490495683)) (node (lf 9372026984762366017742) (lf 1071961172301299750) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 12483354682)) (node (node (lf 123158188531870) (lf 8486340043499488362550) (lf 123158188531870) (lf 123158188531870)) (node (lf 14027448523) (lf 134704133701680) (lf 14027448523) (lf 14027448523)) (lf 206716307161176) (lf 125354526933016)) (node (node (lf 1466419) (lf 8634103149472806371386) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 87967238717448) (lf 8120901657) (lf 8120901657)) (lf 3293463) (lf 8855473066865280729112))) (node (node (node (lf 147337511018500) (lf 128657222615126) (lf 147337511018500) (lf 147337511018500)) (node (lf 140200686117051) (lf 128657894621290) (lf 140200686117051) (lf 140200686117051)) (node (lf 2040037) (lf 7674728321559367811092) (lf 2040037) (lf 2040037)) (lf 3244399)) (node (node (lf 7896026205551422750854) (lf 1035947772606201900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8486466154191170060422) (lf 1130491476795719692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 972891874627551280) (lf 974947) (lf 974947)) (lf 16644104312)) (node (node (lf 10773348927599370608644) (lf 8855337975369133785142) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1728595) (lf 1103496271203270726) (lf 1728595) (lf 1728595)) (lf 2007229) (lf 8486313005409049673752)) (node (node (lf 29140480991253) (lf 981902379396546624) (lf 29140480991253) (lf 29140480991253)) (node (lf 137453651968154) (lf 114354578391048) (lf 137453651968154) (lf 137453651968154)) (lf 3195179) (lf 125355869110316))) (node (node (node (lf 663565) (lf 17047486590) (lf 663565) (lf 663565)) (node (lf 9371806279240076607646) (lf 1144050659827368056) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224444023324234301610) (lf 972859988789985302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633)) (node (node (lf 10805780631) (lf 7379517383576880857140) (lf 10805780631) (lf 10805780631)) (node (lf 12101460473106039078920) (lf 137998776008726) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2056403) (lf 7969930297422576746566) (lf 2056403) (lf 2056403)) (lf 963880280480464968)) (node (node (lf 129205167038635) (lf 8486529194683838267446) (lf 129205167038635) (lf 129205167038635)) (node (lf 729157) (lf 765693303332175880) (lf 729157) (lf 729157)) (lf 17249067233) (lf 1008911879848329240)) (node (node (lf 16577388695) (lf 8634103152771341254720) (lf 16577388695) (lf 16577388695)) (node (lf 7181492323) (lf 972886377069330440) (lf 7181492323) (lf 7181492323)) (lf 3359035) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (node (lf 1414164371814629402) (lf 1053962172994764872) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789637) (lf 972854491231944716) (lf 15369789637) (lf 15369789637)) (lf 3490121)) (node (node (lf 12013756563) (lf 8633886968994110799916) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 134700240912392) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735787) (lf 7969849211738563002400) (lf 140203907735787) (lf 140203907735787)) (lf 119856969080856)) (node (node (lf 12819112095) (lf 8412679166894570913844) (lf 12819112095) (lf 12819112095)) (node (lf 15906513099) (lf 138002265882662) (lf 15906513099) (lf 15906513099)) (lf 17114800375) (lf 1144039658738401380)) (node (node (lf 129753983303820) (lf 8486403096093294919738) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108004270019068054) (lf 1071939182068416520) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3416479) (lf 1117012564556840984))) (node (node (node (lf 10000375941) (lf 14631370824) (lf 10000375941) (lf 10000375941)) (node (lf 12685058221) (lf 9372026963314640552008) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941383) (lf 81367081975828) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 1252047977019793426) (lf 8855301941074556616748) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 15369543813) (lf 138001863180296) (lf 15369543813) (lf 15369543813)) (node (lf 9372026984762097385646) (lf 8781505956480817807402) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 13422911560)) (node (node (lf 2617548835) (lf 7379562420672666271798) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 16845094960) (lf 16040714443) (lf 16040714443)) (lf 2040025) (lf 136349643374616)) (node (node (lf 3557187603) (lf 9371981919621785370682) (lf 3557187603) (lf 3557187603)) (node (lf 123709622509721) (lf 130849265975304) (lf 123709622509721) (lf 123709622509721)) (lf 3244315) (lf 9371999915328597213208))) (node (node (node (lf 1433739) (lf 1835226) (lf 1433739) (lf 1433739)) (node (lf 105015911309487) (lf 1053967671760863332) (lf 105015911309487) (lf 105015911309487)) (node (lf 2040009) (lf 7969885233938512265236) (lf 2040009) (lf 2040009)) (lf 3408241)) (node (node (lf 48929945346069) (lf 1144034163663290412) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120453701) (lf 134699570036748) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 7674728344649111994430) (lf 679987) (lf 679987)) (lf 900814492534374444)) (node (node (lf 161635054829607) (lf 1008923976489680950) (lf 161635054829607) (lf 161635054829607)) (node (lf 5839151123) (lf 675616911396012040) (lf 5839151123) (lf 5839151123)) (lf 69826438225983) (lf 1008906382290108440)) (node (node (lf 169328347742228) (lf 8855401031261475225664) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622460577) (lf 891817184522125320) (lf 123709622460577) (lf 123709622460577)) (lf 3457325) (lf 136350985551916))) (node (node (node (lf 401441) (lf 136354743648356) (lf 401441) (lf 401441)) (node (lf 175926223028272) (lf 9150639028225121796196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906726117) (lf 936831191234248726) (lf 15906726117) (lf 15906726117)) (lf 3539321)) (node (node (lf 14563877013) (lf 8486322028001467220020) (lf 14563877013) (lf 14563877013)) (node (lf 14564270279) (lf 137999447015456) (lf 14564270279) (lf 14564270279)) (node (lf 1728691) (lf 8781623070961850581072) (lf 1728691) (lf 1728691)) (lf 1053952273028038728)) (node (node (lf 8633913991695816810634) (lf 9371972910223507357750) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257321074708) (lf 891794094777597960) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 17249018049) (lf 8855301930079440338968)) (node (node (lf 12953510041) (lf 8855473088855513284672) (lf 12953510041) (lf 12953510041)) (node (lf 15504023779) (lf 1071967769371164680) (lf 15504023779) (lf 15504023779)) (lf 3522875) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 139650460008506) (lf 1597579) (lf 1597579)) (node (lf 105015911276699) (lf 1117015866312949832) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808365607) (lf 5903633724897170210836) (lf 61029808365607) (lf 61029808365607)) (lf 3342667)) (node (node (lf 3556941843) (lf 7896026213243641315372) (lf 3556941843) (lf 3556941843)) (node (lf 14161600707) (lf 137999446966280) (lf 14161600707) (lf 14161600707)) (node (lf 140203907735759) (lf 7969885240535582031904) (lf 140203907735759) (lf 140203907735759)) (lf 1053925884748972056)) (node (node (lf 855771900802187414) (lf 1144034164200161332) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027366541) (lf 1130534359763107882) (lf 14027366541) (lf 14027366541)) (lf 17114783927) (lf 98966247473176)) (node (node (lf 12819226795) (lf 8855401027962940342330) (lf 12819226795) (lf 12819226795)) (node (lf 5973401673) (lf 87963480621064) (lf 5973401673) (lf 5973401673)) (lf 3547567) (lf 1080987066072694808))) (node (node (node (lf 1237127) (lf 128656283091016) (lf 1237127) (lf 1237127)) (node (lf 69823350956091) (lf 1117015867252473942) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 765693303735009300) (lf 1892581) (lf 1892581)) (lf 3359079)) (node (node (lf 118207768879251) (lf 981894681472860204) (lf 118207768879251) (lf 118207768879251)) (node (lf 56630687883331) (lf 138002265882632) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317723713616) (lf 891817184522125360) (lf 202317723713616) (lf 202317723713616)) (lf 1835143)) (node (node (lf 15235113123) (lf 8412580088802280210486) (lf 15235113123) (lf 15235113123)) (node (lf 7583965257) (lf 1130514569895690302) (lf 7583965257) (lf 7583965257)) (lf 2056379) (lf 7379472332187444281368)) (node (node (lf 12148170899) (lf 9372062984415078187066) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 6308544520) (lf 136904298930329) (lf 136904298930329)) (lf 3227941) (lf 98967589650476))) (node (node (node (lf 1695879) (lf 16107913328) (lf 1695879) (lf 1695879)) (node (lf 140200551866527) (lf 1144040763820064870) (lf 140200551866527) (lf 140200551866527)) (node (lf 1630363545429098570) (lf 7969930269934786052116) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539313)) (node (node (lf 18143619751945) (lf 9371972904725949218860) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120453641) (lf 1103490769752735756) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 7969885257028256448574) (lf 2007267) (lf 2007267)) (lf 900819990092513334)) (node (node (lf 1342104577746755618) (lf 9371909859828724056118) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698569923) (lf 891789696731021320) (lf 14698569923) (lf 14698569923)) (lf 140204310388927) (lf 9371765728147973521432)) (node (node (lf 1098981675319574676) (lf 1026940574693621824) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709555343520) (lf 1071961172301299720) (lf 123709555343520) (lf 123709555343520)) (lf 3424565) (lf 105565196386356))) (node (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (node (lf 106115691421857) (lf 9372063007504822370404) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974509) (lf 7969876227838769135638) (lf 1974509) (lf 1974509)) (lf 3359103)) (node (node (lf 18924920850) (lf 1008908583192444980) (lf 18924920850) (lf 18924920850)) (node (lf 1663051) (lf 1130507970812559392) (lf 1663051) (lf 1663051)) (lf 2007221) (lf 1144024265575612488)) (node (node (lf 26941055131685) (lf 9150666024534118629430) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 1071938082556772360) (lf 48934106488855) (lf 48934106488855)) (lf 9482770504547611443392) (lf 1008916277894905880)) (node (node (lf 1581237) (lf 9150639008433912496192) (lf 1581237) (lf 1581237)) (node (lf 15772475619) (lf 1071975465952673800) (lf 15772475619) (lf 15772475619)) (lf 3350935) (lf 15033876534))))) (node (node (node (node (node (lf 548883) (lf 136351656640566) (lf 548883) (lf 548883)) (node (lf 16711688345) (lf 1008923977697640520) (lf 16711688345) (lf 16711688345)) (node (lf 8634112179769926238370) (lf 6272568601973985820684) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 9150666053121420951658) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 837756402512576650) (lf 1008911881727377460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15772278987) (lf 138001997414436) (lf 15772278987) (lf 15772278987)) (lf 8121147447) (lf 1080981567373705302)) (node (node (lf 1351106279510458380) (lf 8412580091001303466042) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748119) (lf 855766396733407240) (lf 119311441748119) (lf 119311441748119)) (lf 3227907) (lf 8412679151501408124952))) (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (node (lf 9224218816401005428890) (lf 8855473093253559795784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400238163494748198) (lf 7969687075554907602964) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359063)) (node (node (lf 98966248267922) (lf 7379535393577343860780) (lf 98966248267922) (lf 98966248267922)) (node (lf 6778560579) (lf 134701583253512) (lf 6778560579) (lf 6778560579)) (node (lf 140203773485231) (lf 118753564753956) (lf 140203773485231) (lf 140203773485231)) (lf 12080701492)) (node (node (lf 123708011454617) (lf 7379535399074901999670) (lf 123708011454617) (lf 123708011454617)) (node (lf 129756332376204) (lf 134703462531120) (lf 129756332376204) (lf 129756332376204)) (lf 2039929) (lf 117657945423896)) (node (node (lf 7583703085) (lf 1144034164602814522) (lf 7583703085) (lf 7583703085)) (node (lf 66526426882073) (lf 909815090625380360) (lf 66526426882073) (lf 66526426882073)) (lf 3211543) (lf 9150611964845915668504))) (node (node (node (lf 1400971) (lf 15034138710) (lf 1400971) (lf 1400971)) (node (lf 106115691405495) (lf 9372062999808240975958) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892553) (lf 1071938082557001748) (lf 1892553) (lf 1892553)) (lf 3441003)) (node (node (lf 7895918115861830975622) (lf 8855401020266358947884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 127008023044291) (lf 16845094920) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177937) (lf 936857579513495600) (lf 16175177937) (lf 16175177937)) (lf 15704612970)) (node (node (lf 10773132750418740527108) (lf 9371810780636921724982) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16174948553) (lf 1103490773510832196) (lf 16174948553) (lf 16174948553)) (lf 2105581) (lf 8855211858086892765208)) (node (node (lf 12550824083) (lf 8855337980866691924032) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454455960) (lf 107756703318024) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3260711) (lf 117659287601196))) (node (node (node (lf 106505) (lf 15705309290) (lf 106505) (lf 106505)) (node (lf 9371810785588751548574) (lf 1144046261378203760) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419)) (lf 3252619)) (node (node (lf 10330573011789929414664) (lf 9372062976718496792620) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 48933703852041) (lf 1103489670777962516) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 7969885260326791331908) (lf 2023635) (lf 2023635)) (lf 900822189115768890)) (node (node (lf 129204361732267) (lf 1144034164334379062) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973368853) (lf 720657306387382280) (lf 5973368853) (lf 5973368853)) (lf 1148555360443678910) (lf 9371783742546483036184)) (node (node (lf 11437512784544503578662) (lf 1144034165005467712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 1071964470836232200) (lf 6913040483) (lf 6913040483)) (lf 3408183) (lf 125356405981236)))) (node (node (node (node (lf 1204357) (lf 14631256122) (lf 1204357) (lf 1204357)) (node (lf 34638576050203) (lf 9371909869724328706120) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542244) (lf 7453205258689818394636) (lf 195719848542244) (lf 195719848542244)) (lf 3293511)) (node (node (lf 10403111059) (lf 6862999537914772619308) (lf 10403111059) (lf 10403111059)) (node (lf 5570650179) (lf 137998104625160) (lf 5570650179) (lf 5570650179)) (node (lf 69826438324327) (lf 891800691847594016) (lf 69826438324327) (lf 69826438324327)) (lf 864774700399067160)) (node (node (lf 8043618172539877081226) (lf 9371810779537410097204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 129207314768067) (lf 16442064934) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679) (lf 136354475335800)) (node (node (lf 130303739125901) (lf 9371810782835944980538) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211661586583) (lf 936831191234035720) (lf 118211661586583) (lf 118211661586583)) (lf 3293443) (lf 9371909843336049639448))) (node (node (node (lf 2483200005) (lf 136352327729216) (lf 2483200005) (lf 2483200005)) (node (lf 12685107373) (lf 9150639012831959007304) (lf 12685107373) (lf 12685107373)) (node (lf 16040911047) (lf 7969714097152671875092) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 1237015) (lf 7379562415175108132908) (lf 1237015) (lf 1237015)) (node (lf 15369543875) (lf 134702925594632) (lf 15369543875) (lf 15369543875)) (node (lf 9372026984762366017710) (lf 972885277557686310) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 12886007872)) (node (node (lf 1008911880453079192) (lf 8633913996089433210934) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027448519) (lf 138002668585008) (lf 14027448519) (lf 14027448519)) (lf 25233924184) (lf 126454038577176)) (node (node (lf 3691421747) (lf 9371972912422530613306) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 93461307228168) (lf 66526426767385) (lf 66526426767385)) (lf 3326231) (lf 9371981900930087698456))) (node (node (node (lf 11610988677) (lf 131955757547606) (lf 11610988677) (lf 11610988677)) (node (lf 140200686117047) (lf 131956429504624) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876169) (lf 7969876226739257507860) (lf 1876169) (lf 1876169)) (lf 3285391)) (node (node (lf 1253401) (lf 1053962171115716652) (lf 1253401) (lf 1253401)) (node (lf 8486466157489772093574) (lf 137998104821772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974899) (lf 118753564753968) (lf 974899) (lf 974899)) (lf 16644137080)) (node (node (lf 56628540137507) (lf 9150485880549023481910) (lf 56628540137507) (lf 56628540137507)) (node (lf 712787) (lf 1130517868967493702) (lf 712787) (lf 712787)) (lf 1941693) (lf 6863008534118911098904)) (node (node (lf 169328347856932) (lf 8412679173491640680512) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126020317460381850) (lf 118753161773064) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244331) (lf 126455380754476))) (node (node (node (lf 270345) (lf 126459138850916) (lf 270345) (lf 270345)) (node (lf 1581121) (lf 8855473108646722584676) (lf 1581121) (lf 1581121)) (node (lf 9224435015574619766954) (lf 765694403246637078) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3449251)) (node (node (lf 119307817394327) (lf 7896026217641687826484) (lf 119307817394327) (lf 119307817394327)) (node (lf 114912455614661) (lf 1130491477735243802) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056371) (lf 8781587036667273412678) (lf 2056371) (lf 2056371)) (lf 123158725189704)) (node (node (lf 129205167022243) (lf 8634103147273783115830) (lf 129205167022243) (lf 129205167022243)) (node (lf 729109) (lf 81367081844744) (lf 729109) (lf 729109)) (lf 17249067201) (lf 8412580072309605793816)) (node (node (lf 1107989974220161174) (lf 9150611986836148224064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6913024067) (lf 108857959956488) (lf 6913024067) (lf 6913024067)) (lf 3391803) (lf 136351522422836)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (node (lf 1414162721943142426) (lf 1117012567778066504) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676933) (lf 7969849200743446724620) (lf 15906676933) (lf 15906676933)) (lf 3195211)) (node (node (lf 14161240211) (lf 6863008545114027376684) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 137998775795720) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090831) (lf 7305793446681575456800) (lf 132507192090831) (lf 132507192090831)) (lf 123155503964184)) (node (node (lf 10671579287) (lf 8855401024664405458996) (lf 10671579287) (lf 10671579287)) (node (lf 14027415693) (lf 138002668584998) (lf 14027415693) (lf 14027415693)) (lf 16712130775) (lf 1080990363466727526)) (node (node (lf 1062952877763674252) (lf 8633977048683239768122) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108004270018969750) (lf 891797393312530440) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3449251) (lf 1144034162321113112))) (node (node (node (lf 13221601413) (lf 15034024008) (lf 13221601413) (lf 13221601413)) (node (lf 864795044787683500) (lf 9372062992111659581512) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1108016365720846534) (lf 972858889278357524) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457381)) (node (node (lf 1252047979033067543) (lf 9150449846254446313516) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1026930679425286276) (lf 134703462531080) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9372022478413690945710) (lf 7969876238833885413418) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 14362402902)) (node (node (lf 2885984291) (lf 7896071254737473241142) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 138004682096688) (lf 16040714439) (lf 16040714439)) (lf 2089211) (lf 139648178307096)) (node (node (lf 3959873587) (lf 9150639005135377612858) (lf 3959873587) (lf 3959873587)) (node (lf 119311441666201) (lf 3221536776) (lf 119311441666201) (lf 119311441666201)) (lf 3277083) (lf 9150666008041444212760))) (node (node (node (lf 1695883) (lf 15302606948) (lf 1695883) (lf 1695883)) (node (lf 105015911309471) (lf 1117018066544164964) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117024664420122824) (lf 891794096388620308) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3441009)) (node (node (lf 18143619768329) (lf 8486529189186280128556) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933166964805) (lf 137998104920076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 7969876249829001691198) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963864887317676076)) (node (node (lf 1324114369164140578) (lf 8412679167994082541622) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14698602707) (lf 720652908340805640) (lf 14698602707) (lf 14698602707)) (lf 1720444884563640414) (lf 8412535036313332006936)) (node (node (lf 12685058227) (lf 9150548936441364922432) (lf 12685058227) (lf 12685058227)) (node (lf 141302345441441) (lf 936853181466918920) (lf 141302345441441) (lf 141302345441441)) (lf 3178801) (lf 139649520484396))) (node (node (node (lf 663585) (lf 139653278580836) (lf 663585) (lf 663585)) (node (lf 175926223028256) (lf 9371999957110039068772) (lf 175926223028256) (lf 175926223028256)) (node (lf 1941739) (lf 972859988790083606) (lf 1941739) (lf 1941739)) (lf 3187075)) (node (node (lf 14563942553) (lf 8855256909476329340980) (lf 14563942553) (lf 14563942553)) (node (lf 14564270277) (lf 1130496975696117792) (lf 14564270277) (lf 14564270277)) (lf 9224480056518695862450) (lf 1080973870792310856)) (node (node (lf 8633913990596238000266) (lf 9150620988537844842550) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 936830091722391560) (lf 1761367) (lf 1761367)) (lf 17248952545) (lf 9150449835259330035736)) (node (node (lf 16711688375) (lf 9150620994035402981440) (lf 16711688375) (lf 16711688375)) (node (lf 15772459235) (lf 972891874627551240) (lf 15772459235) (lf 15772459235)) (lf 3211583) (lf 109963377180726)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (node (lf 105015911211163) (lf 1144037464077221960) (lf 105015911211163) (lf 105015911211163)) (node (lf 65428391780391) (lf 675621310516346900) (lf 65428391780391) (lf 65428391780391)) (lf 3391829)) (node (node (lf 3556974613) (lf 8412535047308448284716) (lf 3556974613) (lf 3556974613)) (node (lf 15235342531) (lf 16441966600) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735727) (lf 7969930276531855818784) (lf 140203907735727) (lf 140203907735727)) (lf 1080947482513244184)) (node (node (lf 1318945) (lf 1117015864970772532) (lf 1318945) (lf 1318945)) (node (lf 15906513037) (lf 134702925594672) (lf 15906513037) (lf 15906513037)) (lf 16577781975) (lf 100065759117336)) (node (node (lf 16040452267) (lf 1026940574290968634) (lf 16040452267) (lf 16040452267)) (node (lf 8120901719) (lf 87964151709704) (lf 8120901719) (lf 8120901719)) (lf 3383707) (lf 1117015863091724312))) (node (node (node (lf 1630343) (lf 131954818023496) (lf 1630343) (lf 1630343)) (node (lf 69823350956087) (lf 8634112172065223917654) (lf 69823350956087) (lf 69823350956087)) (node (lf 16712081639) (lf 882786895388868628) (lf 16712081639) (lf 16712081639)) (lf 3424615)) (node (node (lf 118209782161559) (lf 8633977040986658373676) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762355195970) (lf 134704133701640) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 202317723713584) (lf 972881979022753840) (lf 202317723713584) (lf 202317723713584)) (lf 1835147)) (node (node (lf 124256760709283) (lf 8486367065097252634678) (lf 124256760709283) (lf 124256760709283)) (node (lf 15101206735) (lf 1130517868430622782) (lf 15101206735) (lf 15101206735)) (lf 2105595) (lf 7895981166252251250712)) (node (node (lf 12550856883) (lf 7896107289032050409536) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570696) (lf 130849265991688) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309861) (lf 100067101294636))) (node (node (node (lf 1433759) (lf 16644784248) (lf 1433759) (lf 1433759)) (node (lf 140200551833775) (lf 1080992568060018794) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630363545429098538) (lf 936830092662407188) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359091)) (node (node (lf 48930482233365) (lf 9150620983040286703660) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 7969930293024530235454) (lf 2007251) (lf 2007251)) (lf 963870384875814966)) (node (node (lf 1342130966025822242) (lf 123159933534262) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14698569875) (lf 909804095508938760) (lf 14698569875) (lf 14698569875)) (lf 1153061709118619886) (lf 7084387477402337886232)) (node (node (lf 1499191) (lf 1035947773948379200) (lf 1499191) (lf 1499191)) (node (lf 140752589619360) (lf 891820483057057800) (lf 140752589619360) (lf 140752589619360)) (lf 3473717) (lf 109963242962996))) (node (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (node (lf 12953575585) (lf 8855491124144743727206) (lf 12953575585) (lf 12953575585)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 155035032051730) (lf 8855274923874838855732) (lf 155035032051730) (lf 155035032051730)) (node (lf 22146539586) (lf 137999447474208) (lf 22146539586) (lf 22146539586)) (lf 2023543) (lf 119861129830486)) (node (node (lf 26941055131661) (lf 9372026953419035902006) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 693636807732150280) (lf 52232641470487) (lf 52232641470487)) (lf 3162371) (lf 8633977029991542095896)) (node (node (lf 1482905) (lf 9371999937318829768768) (lf 1482905) (lf 1482905)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (lf 3375425) (lf 125356540198966))))) (node (node (node (node (node (lf 1161964990027153412) (lf 139650191573046) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 2039961) (lf 8634040106774604464200) (lf 2039961) (lf 2039961)) (node (lf 1876069) (lf 675616913140924428) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 9372063010803357253738) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 972862187813339162) (lf 62129856929895) (lf 62129856929895)) (lf 10201653272)) (node (node (lf 981871590588432522) (lf 8412580087702768582708) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14698504387) (lf 138002265882660) (lf 14698504387) (lf 14698504387)) (lf 8523800679) (lf 1117010364392734806)) (node (node (lf 1351104630041640972) (lf 8486367067296275890234) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415303) (lf 882787994900283400) (lf 135804250415303) (lf 135804250415303)) (lf 3252619) (lf 8634040080386325397528))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (node (lf 9224227823600260169882) (lf 9150620998433449492552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911075) (lf 720657307461222420) (lf 16040911075) (lf 16040911075)) (lf 3424599)) (node (node (lf 810731505810817156) (lf 981886984891351084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6778593349) (lf 138000118136840) (lf 6778593349) (lf 6778593349)) (node (lf 140203773452495) (lf 118753161773094) (lf 140203773452495) (lf 140203773452495)) (lf 12080734260)) (node (node (lf 105563922088088) (lf 981886985562439734) (lf 105563922088088) (lf 105563922088088)) (node (lf 129755929673868) (lf 138001997414448) (lf 129755929673868) (lf 129755929673868)) (lf 206716307161176) (lf 14630977560)) (node (node (lf 7583834161) (lf 1117015865373425722) (lf 7583834161) (lf 7583834161)) (node (lf 8120901705) (lf 936836688792256520) (lf 8120901705) (lf 8120901705)) (lf 3227927) (lf 9371972893730832941080))) (node (node (node (lf 1663115) (lf 125358687682646) (lf 1663115) (lf 1663115)) (node (lf 106115691405487) (lf 125359359737956) (lf 106115691405487) (lf 106115691405487)) (node (lf 16175112393) (lf 7969849205141493235732) (lf 16175112393) (lf 16175112393)) (lf 3457387)) (node (node (lf 7896026202252887867526) (lf 123159933452332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7896134315035445444742) (lf 134706147213320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248952529) (lf 972886377069330480) (lf 17248952529) (lf 17248952529)) (lf 16107233392)) (node (node (lf 10773348927599370608674) (lf 7896107283534492270646) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16175079633) (lf 1103500669115629636) (lf 16175079633) (lf 16175079633)) (lf 2105533) (lf 9371720692151699734552)) (node (node (lf 6863008549520194945170) (lf 9150485886046581620800) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 137453652033738) (lf 108856349163528) (lf 137453652033738) (lf 137453652033738)) (lf 3309863) (lf 14631141420))) (node (node (node (lf 270349) (lf 16107962480) (lf 270349) (lf 270349)) (node (lf 9371810785588751483038) (lf 1144050659424714872) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9224444023324234498250) (lf 765694402843934742) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375481)) (node (node (lf 10330573015638421454856) (lf 6863008549512073887796) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12101460473106039095364) (lf 137998775926806) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023603) (lf 7969930296323065118788) (lf 2023603) (lf 2023603)) (lf 119859250782266)) (node (node (lf 102815948431523) (lf 1026943872557416502) (lf 102815948431523) (lf 102815948431523)) (node (lf 680005) (lf 81366276538376) (lf 680005) (lf 680005)) (lf 17249067257) (lf 7379562404179991855128)) (node (node (lf 11437512784544503578646) (lf 1144037463540351040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 909835981346619400) (lf 7181475939) (lf 7181475939)) (lf 3424567) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 15033909306) (lf 1335429) (lf 1335429)) (node (lf 32439015923739) (lf 123159933681736) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 7969714092754625363980) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408201)) (node (node (lf 12013723795) (lf 981883686356418604) (lf 12013723795) (lf 12013723795)) (node (lf 6644392003) (lf 134700106678280) (lf 6644392003) (lf 6644392003)) (node (lf 1648379043718709350) (lf 936836688792387616) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 900803497418096664)) (node (node (lf 10805829787) (lf 7896107282434980642868) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 16844718118) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798647) (lf 1035953267681312868)) (node (node (lf 103365704237196) (lf 7896107285733515526202) (lf 103365704237196) (lf 103365704237196)) (node (lf 1108004270019068102) (lf 972859988789870600) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3318163) (lf 1026940572009267224))) (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (node (lf 12953559221) (lf 9371999941716876279880) (lf 12953559221) (lf 12953559221)) (node (lf 16577781959) (lf 720657310548230164) (lf 16577781959) (lf 16577781959)) (lf 3375461)) (node (node (lf 47832447000599) (lf 8486367059599694495788) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369576645) (lf 138001460477960) (lf 15369576645) (lf 15369576645)) (node (lf 8855513644349823500462) (lf 972886377069330470) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 12886040640)) (node (node (lf 123158188531864) (lf 8855274924974350483510) (lf 123158188531864) (lf 123158188531864)) (node (lf 16040730831) (lf 134704670638128) (lf 16040730831) (lf 16040730831)) (lf 2040055) (lf 128653061865496)) (node (node (lf 3959857203) (lf 8634112156672061128762) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 3221520392) (lf 123709622509769) (lf 123709622509769)) (lf 3490073) (lf 8855491081263790243864))) (node (node (node (lf 94567463469188) (lf 136353804124246) (lf 94567463469188) (lf 94567463469188)) (node (lf 140200686117039) (lf 136354476015736) (lf 140200686117039) (lf 140200686117039)) (node (lf 2040049) (lf 8781532965983954173972) (lf 2040049) (lf 2040049)) (lf 3309935)) (node (node (lf 18143619768341) (lf 1080983768879988780) (lf 18143619768341) (lf 18143619768341)) (node (lf 8486466157489704943750) (lf 137998104838156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 1071975465952673840) (lf 811091) (lf 811091)) (lf 17046757502)) (node (node (lf 161631833481250) (lf 9371846809433940754486) (lf 161631833481250) (lf 161631833481250)) (node (lf 679955) (lf 1103500669249847366) (lf 679955) (lf 679955)) (lf 1153058959936815292) (lf 7084369463003828371480)) (node (node (lf 169328347856916) (lf 8486466149786613104704) (lf 169328347856916) (lf 169328347856916)) (node (lf 23488880726) (lf 6308626440) (lf 23488880726) (lf 23488880726)) (lf 3260715) (lf 128654404042796))) (node (node (node (lf 401417) (lf 128658162139236) (lf 401417) (lf 401417)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224444022773874507946) (lf 7969759134248457289750) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473785)) (node (node (lf 14563877015) (lf 981884786404933684) (lf 14563877015) (lf 14563877015)) (node (lf 13490512069) (lf 137999044444186) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 972886377472131142) (lf 1859795) (lf 1859795)) (lf 1026930675263766600)) (node (node (lf 6862972516324592599178) (lf 8855464076158700388406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973254165) (lf 855765297221763080) (lf 5973254165) (lf 5973254165)) (lf 17249018097) (lf 8486367048604578218008)) (node (node (lf 1499317) (lf 9371972915721065496640) (lf 1499317) (lf 1499317)) (node (lf 7181459523) (lf 1071965570347876360) (lf 7181459523) (lf 7181459523)) (lf 3440955) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (node (lf 105016045559963) (lf 1144034165542338632) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260036) (lf 8781505939988143390732) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260747)) (node (node (lf 7748434236364146507923) (lf 7084369473998944649260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 137999044263944) (lf 15235326147) (lf 15235326147)) (node (lf 132507192090799) (lf 7969876233336327274528) (lf 132507192090799) (lf 132507192090799)) (lf 1026904286984699928)) (node (node (lf 12819095707) (lf 1035947773143072820) (lf 12819095707) (lf 12819095707)) (node (lf 13624713357) (lf 138000118186026) (lf 13624713357) (lf 13624713357)) (lf 17114783975) (lf 1117019160485757030)) (node (node (lf 1062952877763674252) (lf 9150485882748046737466) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108003719927611542) (lf 972862187813158920) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3482023) (lf 1026943870544150552))) (node (node (node (lf 13221666949) (lf 125357748158536) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 123159933796438) (lf 1564735) (lf 1564735)) (node (lf 16175128805) (lf 81367081992212) (lf 16175128805) (lf 16175128805)) (lf 3506533)) (node (node (lf 1252047979033059346) (lf 9371810775139363586092) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1630279) (lf 138001997414408) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 7969885246033140170794) (lf 1974385) (lf 1974385)) (lf 1785991)) (node (node (lf 2886000675) (lf 981890284097372214) (lf 2886000675) (lf 2886000675)) (node (lf 1071971074416656582) (lf 1130511271360757822) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2056427) (lf 6715389545532692463640)) (node (node (lf 12550840499) (lf 9371999934020294885434) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930377) (lf 108856349081608) (lf 136904298930377) (lf 136904298930377)) (lf 3178789) (lf 9372026936926361485336))) (node (node (node (lf 1302663) (lf 15436824678) (lf 1302663) (lf 1302663)) (node (lf 140200551866551) (lf 1144039664308437092) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925227) (lf 8781541973183208931348) (lf 1925227) (lf 1925227)) (lf 3457393)) (node (node (lf 48930482233367) (lf 8634103141776224976940) (lf 48930482233367) (lf 48930482233367)) (node (lf 40136939708425) (lf 1130507969470382092) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 8781532989073698357310) (lf 2023669) (lf 2023669)) (lf 119858311290924)) (node (node (lf 1400875) (lf 8486466144289054965814) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 76969035268104) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640382) (lf 8855256894083166552088)) (node (node (lf 12148170901) (lf 9371909865326282195008) (lf 12148170901) (lf 12148170901)) (node (lf 141302345375905) (lf 972881979022753800) (lf 141302345375905) (lf 141302345375905)) (lf 3375413) (lf 100067638165556))) (node (node (node (lf 663601) (lf 128658296356966) (lf 663601) (lf 663601)) (node (lf 175926222913568) (lf 9150666049822886068324) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726061) (lf 7969849206241004863510) (lf 15906726061) (lf 15906726061)) (lf 3219847)) (node (node (lf 972865490711134356) (lf 9371765743541136310324) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14564335817) (lf 134700912214048) (lf 14564335817) (lf 14564335817)) (lf 2040053) (lf 1080973871060746312)) (node (node (lf 8633913991695749628042) (lf 9371981917422762115126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 52232775721031) (lf 972858889278226440) (lf 52232775721031) (lf 52232775721031)) (lf 17248952513) (lf 9371810764144247308312)) (node (node (lf 1499289) (lf 9371981922920320254016) (lf 1499289) (lf 1499289)) (node (lf 15369789635) (lf 114355518177288) (lf 15369789635) (lf 15369789635)) (lf 3244351) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (node (lf 9224227824150620029098) (lf 9150611991234194735176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 7010438369321756573716) (lf 61029808136231) (lf 61029808136231)) (lf 3473749)) (node (node (lf 10182836929063844724740) (lf 8633895976193365557292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15235375299) (lf 16844619784) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485287) (lf 8781623044573571514400) (lf 140203773485287) (lf 140203773485287)) (lf 1116976279532273688)) (node (node (lf 4362346521) (lf 1144037462735044660) (lf 4362346521) (lf 4362346521)) (node (lf 15906414733) (lf 138001460478000) (lf 15906414733) (lf 15906414733)) (lf 16577781943) (lf 102264782405656)) (node (node (lf 16040583343) (lf 1053962172055240762) (lf 16040583343) (lf 16040583343)) (node (lf 5973401625) (lf 855771894291628040) (lf 5973401625) (lf 5973401625)) (lf 3195149) (lf 1144037460855996440))) (node (node (node (lf 4899151881) (lf 136352864600136) (lf 4899151881) (lf 4899151881)) (node (lf 69823216705591) (lf 9371981935014948159574) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175128777) (lf 891794094777827348) (lf 16175128777) (lf 16175128777)) (lf 3457383)) (node (node (lf 100615985488019) (lf 8855337969871575646252) (lf 100615985488019) (lf 100615985488019)) (node (lf 1468229558448218178) (lf 138002668584968) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 202317723467824) (lf 1071961172301299760) (lf 202317723467824) (lf 202317723467824)) (lf 15301927012)) (node (node (lf 55528894275619) (lf 8633941017687197483062) (lf 55528894275619) (lf 55528894275619)) (node (lf 16174948559) (lf 1130522266477199422) (lf 16174948559) (lf 16174948559)) (lf 2056429) (lf 981879286967664664)) (node (node (lf 12282388643) (lf 981894682815037504) (lf 12282388643) (lf 12282388643)) (node (lf 1008925627905540248) (lf 891806189405683720) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162407) (lf 102266124582956))) (node (node (node (lf 1695903) (lf 17047437438) (lf 1695903) (lf 1695903)) (node (lf 140200551833759) (lf 1117021365079048298) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630361895557480490) (lf 972858889681436692) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859)) (node (node (lf 48929945329673) (lf 9371981911925203976236) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933703852101) (lf 1103500665357533196) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007219) (lf 8781587032269226901566) (lf 2007219) (lf 2007219)) (lf 119858982346806)) (node (node (lf 1342130966965346338) (lf 1026940574022533174) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 981902380672499858) (lf 936825693675814920) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445881521099734106302) (lf 7896044216647034552344)) (node (node (lf 30239992635415) (lf 1053962172457893952) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589553824) (lf 936856480001851400) (lf 140752589553824) (lf 140752589553824)) (lf 3506485) (lf 117659824472116))) (node (node (node (lf 5570207763) (lf 131957099724906) (lf 5570207763) (lf 5570207763)) (node (lf 12953559201) (lf 9150639029324633423974) (lf 12953559201) (lf 12953559201)) (node (lf 1941733) (lf 8781541974282720559126) (lf 1941733) (lf 1941733)) (lf 3408255)) (node (node (lf 120407194820755) (lf 9371783757939645825076) (lf 120407194820755) (lf 120407194820755)) (node (lf 22146793547) (lf 1130534359092019232) (lf 22146793547) (lf 22146793547)) (lf 8523817079) (lf 123159664713814)) (node (node (lf 24741897609229) (lf 9372062982216054931510) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 720658405899026440) (lf 52232641372183) (lf 52232641372183)) (lf 3187075) (lf 9150485864056349065240)) (node (node (lf 2039989) (lf 9150666030031676768320) (lf 2039989) (lf 2039989)) (node (lf 15504007331) (lf 666609713886167052) (lf 15504007331) (lf 15504007331)) (lf 3408193) (lf 126456051843126))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (node (lf 1116998272919437464) (lf 8855401035659521736776) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 55531981545509) (lf 7969669056758351577100) (lf 55531981545509) (lf 55531981545509)) (lf 3195205)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 9372063014101892137072) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 972865486348124192) (lf 69826572574827) (lf 69826572574827)) (lf 774702707851493400)) (node (node (lf 981886983952621706) (lf 8486367063997741006900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15772246211) (lf 138004682096676) (lf 15772246211) (lf 15772246211)) (lf 8523800663) (lf 1144031962157006934)) (node (node (lf 1351106279510409228) (lf 8855301948771138011194) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311441649815) (lf 891795194289242120) (lf 119311441649815) (lf 119311441649815)) (lf 3260675) (lf 8855401009271242670104))) (node (node (node (lf 4630585349) (lf 128655746220096) (lf 4630585349) (lf 4630585349)) (node (lf 12953559227) (lf 9371981927318366765128) (lf 12953559227) (lf 12953559227)) (node (lf 15504007367) (lf 7231844334202947633172) (lf 15504007367) (lf 15504007367)) (lf 3318163)) (node (node (lf 98966046916740) (lf 8633913990591875072044) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940559313576148996) (lf 16442064904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203773452463) (lf 972881979022753830) (lf 140203773452463) (lf 140203773452463)) (lf 12214919222)) (node (node (lf 123156108132504) (lf 8412553067204515938358) (lf 123156108132504) (lf 123156108132504)) (node (lf 129756332327052) (lf 138002265882672) (lf 129756332327052) (lf 129756332327052)) (lf 25233924214) (lf 15033630744)) (node (node (lf 1369155863667154988) (lf 1144037463137697850) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5973286937) (lf 972865486348091400) (lf 5973286937) (lf 5973286937)) (lf 3277079) (lf 8634112137980363456536))) (node (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (node (lf 106115691405471) (lf 126458871365734) (lf 106115691405471) (lf 106115691405471)) (node (lf 1974501) (lf 7305793440084505690132) (lf 1974501) (lf 1974501)) (lf 3539307)) (node (node (lf 7896026205551489900678) (lf 1026940573351444524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8486430125394151096454) (lf 138004682096648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153054011731837136) (lf 108857959956528) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 16107266160)) (node (node (lf 10773348923200854310916) (lf 8486403093894271664182) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1080987069898670280) (lf 1130514570432561222) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2007277) (lf 7896017195049270280216)) (node (node (lf 1482805) (lf 9371846814931498893376) (lf 1482805) (lf 1482805)) (node (lf 137453652033690) (lf 111055640854536) (lf 137453652033690) (lf 137453652033690)) (lf 3162411) (lf 15033794604))) (node (node (node (lf 401421) (lf 16644833400) (lf 401421) (lf 401421)) (node (lf 9371810785588483047582) (lf 1144040764222718054) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224444023324234498218) (lf 82466593603606) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408249)) (node (node (lf 10268893333) (lf 7084369478396991160372) (lf 10268893333) (lf 10268893333)) (node (lf 12101460473106039095304) (lf 134700241125398) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2056419) (lf 936856480941473860) (lf 2056419) (lf 2056419)) (lf 963875882433953856)) (node (node (lf 129204227498147) (lf 1144037462869262390) (lf 129204227498147) (lf 129204227498147)) (node (lf 679957) (lf 81366410756104) (lf 679957) (lf 679957)) (lf 17249067249) (lf 7896071238244798824472)) (node (node (lf 12819292311) (lf 8486529200181396406336) (lf 12819292311) (lf 12819292311)) (node (lf 6778806339) (lf 936857579513495560) (lf 6778806339) (lf 6778806339)) (lf 3522871) (lf 128654940913716)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (node (lf 1414164371814629418) (lf 1035947774485250120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848296484) (lf 891789696731316236) (lf 195719848296484) (lf 195719848296484)) (lf 3457353)) (node (node (lf 14161207443) (lf 8486313016404165951532) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 137998641561608) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 972865486348222496) (lf 132507192090855) (lf 132507192090855)) (lf 963853892201398296)) (node (node (lf 10805829783) (lf 9371846808334429126708) (lf 10805829783) (lf 10805829783)) (node (lf 14027415749) (lf 134703328296998) (lf 14027415749) (lf 14027415749)) (lf 7986667575) (lf 1080989263955099748)) (node (node (lf 129754989961386) (lf 981894682412384314) (lf 129754989961386) (lf 129754989961386)) (node (lf 972895731106496662) (lf 82469680496648) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326211) (lf 1035947771264024600))) (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (node (lf 12953559213) (lf 9150666034429723279432) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 765693303332306964) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)) (node (node (lf 1252030384833749010) (lf 8633941012189639344172) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 13490495621) (lf 134703328296968) (lf 13490495621) (lf 13490495621)) (node (lf 9372026984762365821102) (lf 7969849217236121141290) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 13422878792)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 138003205521456) (lf 13893198023) (lf 13893198023)) (lf 2105593) (lf 131951596797976)) (node (node (lf 3557187619) (lf 8855473085556978401338) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930391) (lf 118753161674760) (lf 136904298930391) (lf 136904298930391)) (lf 3195163) (lf 9150638986443679940632))) (node (node (node (lf 1302667) (lf 139652339056726) (lf 1302667) (lf 1302667)) (node (lf 140200686117023) (lf 1035953273251348580) (lf 140200686117023) (lf 140200686117023)) (node (lf 1974473) (lf 7674737328758622568468) (lf 1974473) (lf 1974473)) (lf 3375473)) (node (node (lf 13745439023113) (lf 1117012565899018284) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 1130496974353940492) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 7305793463174249873470) (lf 811059) (lf 811059)) (lf 17046790270)) (node (node (lf 161635054706722) (lf 981902378725457974) (lf 161635054706722) (lf 161635054706722)) (node (lf 5839151171) (lf 666609712007053320) (lf 5839151171) (lf 5839151171)) (lf 2089087) (lf 7896026202248525037592)) (node (node (lf 1387137825643986964) (lf 8634040102376557953088) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345441489) (lf 882809985133166600) (lf 141302345441489) (lf 141302345441489)) (lf 3391789) (lf 131952938975276))) (node (node (node (lf 663561) (lf 131956697071716) (lf 663561) (lf 663561)) (node (lf 1441187619047604256) (lf 8855491123045232099428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177963) (lf 891795194289455126) (lf 16175177963) (lf 16175177963)) (lf 3506553)) (node (node (lf 10805780629) (lf 1008906384169156660) (lf 10805780629) (lf 10805780629)) (node (lf 14027399367) (lf 1130507970409906202) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 8781623065464292442182) (lf 1859763) (lf 1859763)) (lf 1035937874518523976)) (node (node (lf 8633859947400709554314) (lf 9150611981338590085174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565269) (lf 882786895388639240) (lf 565269) (lf 565269)) (lf 17249018081) (lf 8633941001194523066392)) (node (node (lf 1581239) (lf 8634112159970596012096) (lf 1581239) (lf 1581239)) (node (lf 7181459491) (lf 972888576092618760) (lf 7181459491) (lf 7181459491)) (lf 3473723) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (node (lf 103916399583387) (lf 1080987069293920328) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 7969885229540465754124) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 1220629) (lf 7379517379178834346028) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 134700912082952) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735783) (lf 882793494203629600) (lf 140203907735783) (lf 140203907735783)) (lf 1035911486239457304)) (node (node (lf 12819095703) (lf 1117012566435889204) (lf 12819095703) (lf 12819095703)) (node (lf 15906513093) (lf 1130507971483648042) (lf 15906513093) (lf 15906513093)) (lf 17114783959) (lf 94568200896536)) (node (node (lf 129754989961356) (lf 9371846811632964010042) (lf 129754989961356) (lf 129754989961356)) (node (lf 1777753) (lf 87963346403336) (lf 1777753) (lf 1777753)) (lf 3514795) (lf 1053965468308422680))) (node (node (node (lf 107762072780933) (lf 126457259802696) (lf 107762072780933) (lf 107762072780933)) (node (lf 35738356244535) (lf 1053965472469172310) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023753) (lf 972858889278373908) (lf 15504023753) (lf 15504023753)) (lf 3539301)) (node (node (lf 100615582834835) (lf 7896107278036934131756) (lf 100615582834835) (lf 100615582834835)) (node (lf 56630687899719) (lf 134703730999304) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 972870984309342250) (lf 62129856716849) (lf 62129856716849)) (lf 1785995)) (node (node (lf 12013887651) (lf 1008911881861595190) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 1130512370872401982) (lf 1712209) (lf 1712209)) (lf 2056411) (lf 7084324427007554584600)) (node (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 123709622395033) (lf 118753161691144) (lf 123709622395033) (lf 123709622395033)) (lf 3195173) (lf 9372062965723380514840))) (node (node (node (lf 1433735) (lf 15705260138) (lf 1433735) (lf 1433735)) (node (lf 140200551866543) (lf 1053968771272491110) (lf 140200551866543) (lf 140200551866543)) (node (lf 61030076604459) (lf 7969903248337021779988) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 48929945346057) (lf 8855464070661142249516) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933703852103) (lf 1103489670241091596) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056437) (lf 7674737351848366751806) (lf 2056437) (lf 2056437)) (lf 1026915282100977708)) (node (node (lf 58827831877675) (lf 9150548930943806783542) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 882782497342062600) (lf 14430134419) (lf 14430134419)) (lf 1720444884563509310) (lf 9150404799263056248856)) (node (node (lf 12685058197) (lf 123159933616192) (lf 12685058197) (lf 12685058197)) (node (lf 140752589619408) (lf 104459913379848) (lf 140752589619408) (lf 140752589619408)) (lf 3391797) (lf 102266661453876))) (node (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (node (lf 12953575613) (lf 9372026978707803340900) (lf 12953575613) (lf 12953575613)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957)) (lf 3416479)) (node (node (lf 1269787) (lf 7084387492795500675124) (lf 1269787) (lf 1269787)) (node (lf 972891882211819716) (lf 137999447097376) (lf 972891882211819716) (lf 972891882211819716)) (lf 2007269) (lf 1117002667811340360)) (node (node (lf 1417261) (lf 9371999931821271629878) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 81370168852488) (lf 52232775720983) (lf 52232775720983)) (lf 17248821441) (lf 7896107267041817853976)) (node (node (lf 2039991) (lf 8855491103254022799424) (lf 2039991) (lf 2039991)) (node (lf 15369789603) (lf 118753564753928) (lf 15369789603) (lf 15369789603)) (lf 3309887) (lf 14631223350)))) (node (node (node (node (lf 1597603) (lf 14631305280) (lf 1597603) (lf 1597603)) (node (lf 9224227824150620029082) (lf 9371972920119112007752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400242012121219142) (lf 7231799298206673846292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490133)) (node (node (lf 810731505810817156) (lf 9371765739143089799212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1613893) (lf 16441982984) (lf 1613893) (lf 1613893)) (node (lf 131407411994799) (lf 972881979022753828) (lf 131407411994799) (lf 131407411994799)) (lf 11543830572)) (node (node (lf 123705863954585) (lf 8855473082258443518004) (lf 123705863954585) (lf 123705863954585)) (node (lf 129756332376260) (lf 134703328297008) (lf 129756332376260) (lf 129756332376260)) (lf 16577650871) (lf 105563317338136)) (node (node (lf 4362477613) (lf 1080983769819512890) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 882793492458504200) (lf 66526426882121) (lf 66526426882121)) (lf 3195157) (lf 8486529178191163850776))) (node (node (node (lf 1155211) (lf 139651399532616) (lf 1155211) (lf 1155211)) (node (lf 1432179870104240182) (lf 8855491115348650704982) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1974503) (lf 936830091722620948) (lf 1974503) (lf 1974503)) (lf 3359083)) (node (node (lf 118209782210711) (lf 9371846803936382615596) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468229559387742274) (lf 134704670638088) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 17248952559) (lf 891820483057057840) (lf 17248952559) (lf 17248952559)) (lf 15436144742)) (node (node (lf 55528894341157) (lf 8855301946572114755638) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709085573321) (lf 138001460740158) (lf 123709085573321) (lf 123709085573321)) (lf 2056381) (lf 8486276976612030644248)) (node (node (lf 12282388627) (lf 8486403099391829803072) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570648) (lf 972870983906312200) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211559) (lf 105564659515436))) (node (node (node (lf 1695919) (lf 15302656100) (lf 1695919) (lf 1695919)) (node (lf 7084410014100092207262) (lf 1144042962843320426) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407411962059) (lf 8781623037976501747732) (lf 131407411962059) (lf 131407411962059)) (lf 3424627)) (node (node (lf 48930482233353) (lf 9150638997438796218412) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120437257) (lf 134700106907668) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 8781623061066245931070) (lf 2056439) (lf 2056439)) (lf 119858982379574)) (node (node (lf 96218878664867) (lf 1080983769551077430) (lf 96218878664867) (lf 96218878664867)) (node (lf 729171) (lf 972854491231649800) (lf 729171) (lf 729171)) (lf 1153061709118619838) (lf 981886983549173784)) (node (node (lf 34638307581975) (lf 1080983770222166080) (lf 34638307581975) (lf 34638307581975)) (node (lf 1153045214162190496) (lf 972885277557686280) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522869) (lf 14631206964))) (node (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (node (lf 17248559265) (lf 9150666050922397696102) (lf 17248559265) (lf 17248559265)) (node (lf 15906676909) (lf 7969930271034297679894) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 120409073901723) (lf 7379562419573154644020) (lf 120409073901723) (lf 120409073901723)) (node (lf 181426532737090) (lf 16844636196) (lf 181426532737090) (lf 181426532737090)) (lf 8121147495) (lf 1026938371845161046)) (node (node (lf 26941055082509) (lf 7379562422871689527354) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511405016791359471638) (lf 82465922400264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139) (lf 9371846792941266337816)) (node (node (lf 1581209) (lf 9372026958916594040896) (lf 1581209) (lf 1581209)) (node (lf 15772442819) (lf 5903633720499123699724) (lf 15772442819) (lf 15772442819)) (lf 3440961) (lf 128655075131446))))))
set_option maxRecDepth 524288 in
private def p24800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c02785350a7204bc09a865495e70c6459a4af1821a2b960358adb83ce2bda567c5370a6614e44b1823912492b3658e81df15d12b2e2d285b09517234413a4a5780fe02ba528c20b02b1284611c8270933b19f42f5c6770bd5237e32585cc91a319a42ff48cb8fce229e04d872c9123189c2c545978b2e187a334c66b0cd1186e33b861a8e8306b40e6465582ea2c5a2fdc09b039917a613885fb0bd119261a284c68c5f06b40e5460d89fa149a2e9c10d1aa917260d9823d0421171e2f4867b0cca149a2e1c32d00c11676027865484d314cc29c826903e209922c2c05d0afb12cc21f84ae85fb19cc2e341a785fa069c56742fd82fe05ec580410b85fa042c582857d05f9160614883268afb01b40338abd06262a2a20cc1791ab1042e17e807100da042c13d8a988217042c2be813515fa115c17e85390a6a14cc13081db03ee354c2df85c10b0216142e4864902b605e40cf81a313f227ec4fb848d09fa111c20c8d0b13d1166e6a485268afb15f46ad859115e601ac55245918a7214cc088827b04c207d4092457d8a7e14f40c782fd03322c640f3c07100da2a620d3c1791595042e57e82fd0216079c584845715ca14fc29e85390a6a14cc0d38af104f609840fa81f703da2a840c78aff02f2238446f88a70e82224427e80cf035a0d7e6a5852683cf066458c8af1034f01ac550410b8a7214cc08b81e705fa042c0d3835f1621106e33a859c86bf01d40338b1306262b320d3c5c30216295c17e8d5715fa107409a82fd0a7214cc5a3835f0836056c2e385c90afa16042e985bf1aa6076c130826b034e12dc0338b4b06262b6a20dcafd0a6e14cc242848b08360c4c6a388d0883714f429d85370a66131c531435f95fa107417e8179160508360ed8d5282170bf41068117021601b454a420d85fa08340368aa085cf134c6b0862c841b170c57e841d0832106c52b845705fa14fc29e853b0a7214dc29a853314be2674244820d14b6131c223844f066e2944508806d119605e4205862d0c5e166c2c8865b0c1a134c1af82e694af35b417e45c385fa295c2e14d59826a16240ad85bf14f719d42e44a5795fa0bf453d8a571aae115c0aa853f0a7a14dc29a88cb831e232a6abc5350a6e3494582c06d1571295e0d18b0508ae14dc29a8d57087e295a6abc5370a6a296a582c1790a6a14dc6928b04959300fc0264a7b95fa0bf429e853b09ce137c2198d6f159235640bc8d5714f6131c1898d7308ae2c126b9c5370a6a295a6abc5370a6a355c0ab8a5694f714e429a8d7314f5356629f853d1ade05540c784df09ce10cc29b88c8959335bc26f84e708660bf429b8d471ab22b240bd88c8959301c45644d6f85fa170e2e18d6d80da2a926b5c7cb0fca04fc4354d5f890e21ea6abc5390a6a14cc4d884871359170e08b85390a66079e0cc81e704d1169e2e286270c15162609a814e85fb2bf46b68589161a045c6af8b15026a00e401f85390a6e14d42998aa900de2cac17e85810b7e35bc0a781db082e10741348b2500be34941778d0d164e0b2c5908457070e28441708b2e85fb184c1898b2708ae0bf22c4cb0d15d235ac6af8b15026a2aa40358af71aaa355c576814d00fe170c2c485a7015e032c6bac27b024935ce0ab89ae9ad704446b54d7186fa0afa6afc5390a6606646af82649adf14e429a814d1aa604bc58a819902e9355e29c853303b6355a6b6cad300c62aa2085c041021535ae57b806b155135a619480608b4b198c2d24abd80ea01b455e4d67807e19522d0c6730b412c1e32585b295fb2ccc583853f0a7a063c0cc807116322bf22dec6730b79359633a85ae9a8f14fc29e81968c2b16cc3258614963314e4299811104f60992583cd471ab62c645998179160d358e2d3864b0b85167e33a859e9a0334043328d618cf6196a6adc5390a6a010c6ad4d5f83de09a22c6c58d0b89357633e86418cee1902085c5390a6e042a6adc19902e1356629c853303ce355e13d82609aab14e429b81078082041a6a9c1350299042e045810a9a8f14dc3e24655806201322cac5950ca919e627e86790aa933fe19b831e8bcf0104085426389fa33fa130c26300b609822ccc5990bcd34f669e85e88b2f165c33746799a8e19e26a8c4ff0a4934d669a85e89a9f06b46a6c5291a9707346a4c6670baf19dc2eb45938cd2164c2ff82709a8f166c33285289a8b13f429445fb8b3617ea2abc5090aad350e13981e51a8317ec2f0c67b0bc134fe33c8d3d8cf6175269dc1ab039934e605681e48cbf197c2694d378a6614442ae45ad8b2e16b269ac67b0cc9188e33d86228bb319ac2ec4d33803600742014d318272066c0b74d2f834a047413a4d2d88e60c2418f4d2b8cf219ec3274d298a1208ec0f14d278492087a692c045065e0a5c18642238a7208ac1114d238a72088a690c5330ad6347e117854c9a3b01740934d1b80760cbc68cc2c7084e10b4279438f8a360e3c01d832f058d345e01d832f0589345629880f30785235e23c848111ad0d76044835c9a27138427683909a23015409443938726138c1c74d0f87aa1532686c32b00760bac14782c69a17149c2058d098cce341e33b862e9a0b13a426d8d0389021532680c3e509a533fe29385550cca33f633d867899f714041d1852899f3024c0824cf78a0614a267ac1a1097933ce0d98237041d) (q (ReplayFast.packedGroup 6 0x12bc552c3f908d50aee14282ba8927124c03045c3822e00e42e1429385260aca550c3f308d52a76237846a953306b41074a9586560b12549c1cb0bae17f41384a8f898a130c2a6467b8a620f0233bc19d0961198e331825e8ceb0ccc14782c68ce713e427a82068cd7098412f85170cc706742ad4661822e064604180c0831b06442a5818c8cbf03bc09242ed851e0bb4159465b88e6153214ac60304e50a4e14a829309e5195e2b485b98a2e156a2d3c5b90b950136018804c857b169c15e464d807634621c7c38f0721191614b8d1a8c7714e469345b38a6616ca318c66b0cbd18ae335863a8c4b19ac31245e58cd61792302c66b0c61173e33b85ce8b07198c2c145b98cc616e22bdc6730af5180e30286028be318142f845df8c0a177a30fc62b0c3d184631586108c7f195c322463d8cae18f2307c6570c1d18ce32b86328b1f19ec2c746398cf618fa314c67b0c7117e62fc86288c4f189c32645bb8c4e16ea2bfc6750afd181e33a86068b6f19d42db44d38cc2134a2c7c65b09a500162c780048b0f161c00245838b0600122bfc57f000915ee2bd800494c7010c69848d788fa235a0ecc4f903b1119e29a846682eb010c0ba416d808605b20b7c04302dd05c6021817082e7010c0b945638a66158a2b0c5330ac11576299855c843f14e410f455b8a66156a2afc5330abd0f1e29b83c688d714d423543c98a6e0f221e2c53707890b1e01d82c6818300e406040c78072031a064c0390191031601c80c4818700e4061441589ee1052234c53508d111b629a846c88cb14d423242258a720892110c5390441087629c821c94bf010467c410580820412081c041020504260208108879714dc1e542c980760b22165c03b05950b1601d82c492330a5c68b48df80462b02448c02315691d7e0118ab08dcb008c549464b80462a3a30cc31b0a9918262b4854c8b8706742e145f788fa15322fac3ff0041174632b85d0809b00fc0268125090217ce117818e8ba708c42e6c481031d17162bb822f1a051706240831e859b00ec16645b38922159c2b0459191be16ca2c2c6270bed15f62e086630be9135e2fc8618804f0cb41914003804e000a15ac00511221712013c5d3004d0a0e03c80cd015d083614782b28007000c0118a948007000c09741e7833612ca097c0231559000e001812f09d6137c57281eb021e2bba001c12f0006079c0118609158615440f7859101d2043c29985370f2600ec011853f09ae13ac0608083151e076404d891883cf008c563412f930214ec29f82810006008c29b8533158e2a640978ac28007079c29a8003033614cc2c241e78a6a000c021819b0a7205d40098061065a2af44c0402783ce2602001c00300ba14cc29a805b0af9000e0118ab90ebe0a0c4c0802315420ad409a800301d219d42df85f3004e083457240278072082c011826b004e076c060807701f616cc32585cd0dc926060118aa88ebf14ec29f8281004614dc29c8aa515522a6410589808dcb05640bc8a9c8b23008c29b853315422a4c5638ac303be1642309c3b707bd182626f84e70866008c29b853315422b1c55a8acf158516be3f7823b100d16462a88962856b13ac26f81eb004614dc29c8aa115262b4c55640038c2616bc011800315590a0e552802380460a0c0368aec8047008c6aa428380d601b4141859115ed0a0e036806f0c122cac29b85330a6a2c745998b310aa20ad452f8b250506343452c8b21090a298c1778447142a0a9452a42838a6e14cc0368b1d0c122ccc037806b166215445958283056a2c941958af705de10fc1a38a1507a20c6459782e11641182603680230a6e14e4575832d15aa2c7410586e5161a18245928af115ca249456681ff018e1d7c060838701062cbc06e8ae08c132bac196806d00460a0c29c853715aa2c7410586e5161a0c4c593828915e22b944928acd03fe031c3af80c106e600f403b82bb01f635943044af1804601b40358af709d6137c0f581ef15df03a40924aeb80de01b4595498184da2602574c12507b52b9657e8af295ab2c540cd81e095a7082c0ef8924856b0ad426f84e7086614dc2998b1d161a2ccc5988acf8aa2107452c4a57807e0114191400380060bea4f1c6750c25162e29b8535061b0114186428d890a21ea141c06d00c62b4a0f0c5350a72010c0ba801300860182001c20b000603ea097c55104da278a011c023021e2b92011c02300da2ba2011c4eb09be02ac56a8023025e08d40f5823501562bc408c81df0a6e2bcc090895a825f2bc457f8aef00d62be456a80ab09d6137c0f58a5700da2b32011c06b15e2016c567802315de2c64575402380b602ac0358acf15f62b5427584df15fe07ac011806f1675008e57c8a5703c20774097807f01560a340a785c50c4e182c141802316710a0e02e804f0a6e14d4692830d166e0a0c6b8428d80ba016c02a84df0a6614d4274841709662d0420e8b3705de0b2c1c8826f87a23452011c58b00da008c13780050bfa0a2c146865d8cee19742694a57825e14dc0a685c50c4e16a452b80d7167a01bc59d83d112b52bfe02d8b1915c92bee59f8b1915f52b3e56a80ab09d6137c11a81df03d62b3a57ec5370a6614e456782370476268a579c5370a6614e449a89e3047a260256ac06d16191956078809e804f082c11f40238046009c5798ad4825f) (ReplayFast.packedGroup 6 0x2f3418c81a1032e1b4a0f9cbf70406360c5dc805507b603bc34783ab0e0a07cc0924e1583ae027a709c011000e13e40524ce798b62b8a64bcce707a2325a62dc011000e03c40504c538022001c06580a0985b199c5bbc5d71a752b8e01d8c5316ee0b6c16a82d9059e30b462d8ae30c960bfa616cb7705b60b646164c5d88720aca616cc5d18b60f440358c2c9c231494707c58f0cc937465ba82d716e5326e0388b6a98770b3c1e146118a560ba4308866e986b15d46f34c258bae0742579c05519352b8e00a800709ee0acc57142ff80b20d1c6e882ff08af01b461d42ff896a0c3c18c8a8f08ae2bcc17f8e0901e62fee0368c4095e70154117812900da30940328bfc88af01b461a42ff85fe01b462142ff95e6107402b801305120bfc22a845702de018c5fd4e0d81de38226e0c4fd0aa5351e184846499db0b3c1dd4c9b81e604aa643c28905f5306e1f1840897af37042954baf827e103a13dc53104f51bae16f8c768d2700ec34982d905be311a349c03b16e20b445b74413802a001c20982b284f709ec34986eb00762fdc16c8cec8dd71144375427b840a114413d4a9383562a4a349c2050d252ea665f8d468d2714c4100805900aa04ac228844d068e09ec5f9806b193509ee13d869296ff31a45d780d3190d2d9e01c8b6716fe037460d4b6781ae03445b346db8d261bf41d086ea84f70e9c3754203807600e45fb8b8f06f22faa0f9c039171e080c0f9868f0db603545eb827b1751382e00880070141373e02c8dce9c1301540934bd780722e3c0ef8bd69c0f08ec2ab8e0584e2380e30186829c03175c0e64dff845215326f5cdeb0d0936be6d787409bfb1a5c34682b70d1d374602c8dd09bf713b4278813a959b08ac10f46278262053a199c333058d185e2b38acc891b14642ae42ff85fe12343138616816b01fc05a4df986aa0a742794df786022bb26facb170a552b1e42c8df509f636c41a980a90cae2bb41988ac3022a0674563839500760182563cdf50cae0cc4561819d158d37ce1a98df29beb14044254df3899613241e383c501ee0be41088da508b137c612e80609bdf1f8c04d87289bdb15cc1a283de9bd7026c3514de98cce341c2044de78a72089c2a64de5892e188628a855a8c3b147c279440d8aee347a0e7c2a5039e0dc426684d1081a36e40e641cf8c3a188431985df039d378e1528de187ca10226d1c5190496368a6efc353078a34341ca4d7d822235f26eec3090649376e24283e908b1376611d8272954b01140218aa49baf18143294dd587ca102c65fccbf0c6d374e11a855c9ba313041a34dcf89860d1a6e6ccfd0aa936f60228043154200fc00c800908e636f26e5cdb10d6d37262418560956b11bc55a4dc788ee15326e2c46b08da11bc2584dc3890615526e0c6670bae1d026dfc3a9013635326d9c4791b6536f6192832306820aca6ddc40b1b7318cc2ed4db78cce149a6d3c22f007e010c6d34db5847a098a6d9c045007e0d141914db1808a01041e44d398a1e34e26d7c5df0c41109621284f29b5b08c40ca4dab845e36a601f80430325369e23d81928427055c109845b1b4b18fc2f74ab5808a010c55a40c987ca102a00bc04f002e03246ce86b69b43140c6d04da38ad6157a2ccc59903c936860f285290b331664338422d89f208b26cfc3470645367602280411b39350e28181b3046e350a6cec3530795366e09b813909e53666033807116a5365e09881429b2b14142aa4d93822201826c8c40f1b1f34242934d838072360a6c6c3e50819362e6be80610082348a6c4cb0308b5361e25d8d858b2a19b226bcb1719ed001626b80049b0700ec1c94d818666156a14dc29b0ab610bc1634d7f88ae0bfa07dc07f01f535f6021819900c135ee23984669af317f41394d7780f203ec56580b09ae715a42ad4d718a3a13ca6b7c47d082935b6099817902b53586089808b019134361978d0c9ab7045410d819904bd355e22d8d55846a352e0aa821c9a9317642ff4cb182ae121c6584d4787c6102a698c6290c59349e2b8854c81530d4c1e340a38152002c0514d1b890e155268cc19904cd15b627a856d1559345e237854c9a1b0a5c1634d038ada15320e7c1cf19f3133c2064cbf8bbe072a605c2a508112d6e1848aec969706d46914b47853e34b25a0c51f07292cfe2b9854c967b06ac11d81e4845b08b42a64b3b868234b259cc30907952cde0b48222966b0fcc2324b3386120f12598c2ad064d2cbe27b85f6965715d42a64b2787ee0fd40104b2589c60f12590c22b0a992c7624d8060962f23441394b15833a12b2589c2150a992c4611a8272961b05a42334b0982d20872582c1ad04252c0e3348642960319a4294445d87ca117257fc03f00c12bf62a5831e8b0316041864afb87f2119257ccaf7198a0b8465f4af785aa0b6c6604af395e62e8c0318c0a95e701ac0328b5a95e3044c045810295df02440da8102815f077c0574aed86a60f12575c08515cb04340814aa188e22a82049c103020e024c1e242b5856a053a570c3d30a9917d620085f4886310bc21884f295ab016c0924ad38a32156a14cc29b053213ca567c32b058d2b3624c855a958f00e408b80609587145c560c5690abd2af6239846a957311bc55ac49108d12ac629883c2848f091c0304aad88f215322d3c13302b6169c0a34aa98962))) (q (q (ReplayFast.packedGroup 6 0x2c42d185a914f616142c680291726040c2d58209042e2f445de81df048204d40ae81530a9e122c22a841709662fb2014c03b00722e1c03c80b10b46167c20d802916b20c64024c3bd17cd00a603c80291aee012404e820902ee071c119404d807600e45c3804d03c116ae02a8011042a040a1dec07517890d3613e8124809b01341b981f3859e19ea026c03b009a03cc5f380731741013601d804d03e62e8401d827b80e22f120f9c03b00722e1c1e881e197d60ddc5f4404d809a081401d8039170e07845f4837319d907861bb81a7873e09ec385404d859e0dcc01d86db077a2fa2011c1a7004601341678d150b56326c5b1418b80762e7c5d282d11741027e5e182d11791013601181e1034e07cc02a803b069a195404f889117422dc407983d10c962f9c026806916b1027e32a80550df6027c5b78b9f01e20f443258bdd009a01a45ab409f83160f445cd818b07a22d8c07883cf0df61954349854d013e3662349c31b1b31062e16886fb0caa01543498ba501e2192c0268b5d00ce2f22026cd67031601321a6c023034e00ec1a68c5b16e118661e78618813f027c70d434d8236008c1a6854307ba1c0c18d8065169d2b8608d8d9900ca2d521a6c1f303c2008c0d386550df60d342a683cf18b61a4e3498b728df700ec01c84e909be14dc372839506fa1bea32ac011000e13e432a8a8c9303361425c475f807201945a8434d80e22ee45b540238046069c1a6875f07a201ac01d8c5b18511d7e01181a7059e01ac01d8d15185216ae0788ab0869b0d3416f8023007616aa325ce1515c117e6036806b191516ae0368cc2869b008c0f0803b069a01bc670434d8076078401181a7188e03c41678ab103c2008c01d803918ee069c1e88c9301a60cdc62380f1072e0b94298860f0d3a19b429540238046032c16c82d503c20d342d5802305aa07840d3803907a217e460f80d3184d17e662980228b57008c06581a708af0b3c5584023834e078416a802301e2115a011c2cf034e078416a82d900462ac41a2834d9c163122011c1f3059e069c0f082d505b226041be8059069a0d1c62481e105aa0b3c0f981a713020df4347852f00461d7c325434d8d1e0e5c1d7869d0a56199c30d8371069a02c41e6c3cd0bf216aa3afce13072e14c43af85970d39260601c8c5b183d1d7e07883970022001c05283c103aa14bc28d8371069213ca325c531059e35bc22941e1834e316c0d3875f03c2192c5b9831907a22d3c0328b628c971d7c03182ff06322bda17fc06d17f907863af864b03c20b3c101829f034e0e5c4c082ff15ef01b461f498196e60c645a7806716d51d7e0f082d900ea2daa0a6c13102991c0e62d81a68da7055c679465f8912107a2cbc5970a5514be01d803909da13841ca44c1891208ec6ca41e1834e316c01d8b7100da30f20d3c1f3034e313c0f084c1179601d45f944c18a5e360c1ba84c08a5f00ec6c1803917d22e1c1bb84c18dfa0f5c1ec852f01de1c141d5868e83c3360c01d803903c213041718c7b01ae0ddc34780ef07b21bf2260c03b098238340358c98898301541eb83d90aee197a0f0c2db05b201b466441a78072078436982db034e01b463941a783e61b4c0f084c105b62fec1be82cf05b60b5466380231b0638ac5478703034e01b457b46d383c200ec01c86d300da31ba369c1f303c213040118d83059e00ec3698c3d15f233145918e2b062e0ddc2a684c5034e1c0a373c17b19691b4e03681e08983360c01d84c10da601b466246d3859e360c2608059068e008c16a8cc7151e0bfc70a806d00d6323a260c2cf0db61bf41cf82050e15078671481f31b06078426086d306ea1bf2369c03b0072388a260c2cf17962afc46f8059068e2a3c70a8071174d078671481f31b06015c01d8039002638ac0f08bcb17d22e341be84c1090211cc18d86d302de2eac5af44c19b062afc46f8a8f0e0637440d286e683c307cc0f08e2884db016402b80150b162c6400141e19c56016400a81e10ae613041ed80ef1c262a3c2c5810b000507867158d8300ae00ec01c801303c222445598bc5170e0ddc136854d090211cc18d86d302de2eac5ac426d80ae015401d852f0aee15a41ea87050dce2e841d5826d1c421a3a0f0c2cf1c56360c1ba82d30e06069c70c8bc303c214bc383c3a50e0907863af8d8300ae004c2a6848108e60c6c369816f17562d5a0d3c33700b2015c02a8203062e0c640cb86d30e0e15340f081a713011c1e29785770ad21c14373870719ea36143064e2b8a8a38541ed4e2983e6360c167803b0072192c5b58b71151a2d845ba837d05a62dbc18b8e270dce1bf41a281a50e05389e6c18059007237441a386db151e09f407a4dd18aee153413e83da989f00ec6e88e2718a20b8c6274e2785b6389616c8c589ba300ec6e88b709c472e1c1bb86fc99cf2d341708b4296932d2416f8b42813f00440038231013d331e1018b4483e7339c0f98ae3807601b466382db199507ce67386b903e62b8a710cbd103ea099a70ac0ef0022001c70a4e1f8456040a70ec2d31789386e0038ac89c3300ec55f8ab305a62aba70bc50317eb166c69d4bb983ae2ee25d5c17b02fe2eaa5e6c7030dce06843694bb98022001c0534203802a001c27b82b283e700ec5fb8beb1b06080c16b82d317ea2f840f985430a8a15dc2b986e70e06) (ReplayFast.packedGroup 6 0x3fc0304611847a17242d5c99d0aa916a631f8dda8b3f12246da458589a207322abc4fd0a0623d214dc385053514be282865e84ff140413f40af88ea02ba012c0251b2d13162b483da898701b46cc44ab8476155a254c2270c75092e2b5824a869b06d41a6446388e22cd2230c5671bc9115e2308a628827159469b43d389ca08720c2c13f03090ef633485268497092c24643b387660e4a1a6c22904390c76005801d05650c6e5818528862f12f46c2852a85d30cc40cd846309590b3e28b8353071909fe1cd834b06fd09ee39083a50e6109de28585010a0e2a02137c269144e121451642698912121c5104265881e375c25d40b39ac602ca120c3fd004108261478a94840715d426341f388560cca0d3c26515a6097a0aec47307fe0c1c23241538952017c25540af82d2063a04fc4890aaa19fc2f2862b03c6133c210409d80662b22034c127081a0492016c4ff07c637a429340299c1e149a011c41d029d004e01c8023002600a4016806905b60b5416c8c7918fe0c640318c0680d300e43728097059e01545488b8d05ae0b4c5c58b85062e01a46c18e27171e0dd404e87050ade0f6c1028124813b00e41d28b8c80d3360c37e8375034d00b635c8029002600b403482d507a200e40358c610632018c5ff4069805a00e401486e50026008c548806906f2027c04e8b50813f00e418c815d170a0c4c5bd8285171201ec17d861501f1027601c8029005a0f440328b7c80d30f4401c8b7d06361d7a016c029005a00e45c58075170100b6009802905b200e40368c708053004c04e806900520b5416c809f015e00b464b40af80d600a204fc09d0a62027c61d402d804600a4067801300f2054a014c069013e0274011807900260b3c01480cd0a62115c0f980af07a22e7c2978285005a2e6c3498345082a09a2057c09d013e07cc01d8039015e062e26d84d5072902be011809d013e01a401480cd08ae07cc0c5852f0a6202bc167805900ae00ec101847908fa11cc229851b086612bc1208ac284070f4c1044029813e027401485310d3900a604f809d059e148c1e08069004601e4009820305a20dcc0148be0840702741cb809f00d214ac336860f05d20a9434a847d0a5e1052034c09f013a0e5c011829f00d214c410180cd0d3a18440358203859e00540038c5d059e02bc04e820304ee14c404f805507860f4c209826e84ef02742988069053e027c1cb801300460b3c13b869d1bfa1a5c27f85250cda183c174827b061e2bb43484277819e2e9418c827684db0f1c18640af84da2b6a034c073059e027c04e8ab100d2004c16c82cf013e027405783d3040609fc18e807516a909fe136805504df0d342a640af85b202ba134cb9908a6105c13f8b96813f0274137809f04d203cc03980ae856b077c138427f82620ad2134c26901e6011c03282779b322e6a134c0f304d20c6413b8b5284d303cc5d28071179102be03a8b9a813f09bc04e80f3013e02bc134831315c109de0388b5484d32e6c1898d98815f004c04e826f01e6032c011826904ee0a240578b9f00e22f0a057c079005a09fc5cc8b9d015e168c2bf8131172d09fe016807900e22f045d980af0b4615fc0988bac84ef2e8c0388bc684d3015c02a826904ee0ef413f800704562b221dec54b064909a6134809d04de027c07982cf077a130c6e78324898709a407983cf0986153457086931735130e2a38324877b0ef430c841b952e01c455343bd859e01641a383bd00e22a9c54743bd952e2a3a134c05700aa09a40014379879e153204fc26f0026027c04e80f300e2062a13fc1f504bd09be04e80f300260b54137806b04fe0c640368c8884ff01ac04e80f300c601b4604426f802609bc04e427b85b201b4646426f85b203cc036806b191902760118013013a033c03c8ae302a70df4014c3cd00510276011815301a2004c1bc809d1b060814383409d807600e404e415382a6004a0f0c5670a99054e6c18bf706fa1aca01ec4e309e207aa014c37d0161004e014803b002600f40f08cc505c6330c01d831900c6303a01ec029007a054c0798684848301546ba401382a600a401182cf0076004c1208d15005200ec0118153002609045a4889107a609bc104c54d04fa0822137c0290076008c0a98013048203cc13d8153005200ec0118013048214c4079826f019e1a741cb811b0d1611e434d852b0cce19c4683860304fe1a1c13ac1a104e909fe23f84750d2a378c34c426f807600e43758c7a802700ec02b8013077a2be413f8d8304de0c6c261847d090211cc0b7841b179a131436b82a50732338a262c03b07321b9c60b441b824609ee0fc8dea84df09fc01d889104de0ef46e8827a84ff00ec13782cf00b2373c1a3827b098a09f413f43bd81e60f44704426f859e09bc673427f807622442a6427b807609ec0368af884f70f44579424184820b8c1708ce08483338c16f8ce884130154079812482a700ec0a98c8b03c301b4014415d80aa00440038e1f1591054e0358028809b136c1e240298076008c0268029009309ec5d04029807600a45f480f30076015409383d1009100a601d8039170e0b3c1cb80d106da0e945ed8029007600e45c380d1072e025c07a809d87261a3a014c41300762acc44880290a9a09fc688856f1b061c12014c03b00722e1c03c8bb500b2015c02a801104fa)) (q (ReplayFast.packedGroup 6 0x28e2629c4fd0a0613fc4ba4c4f86622b82624c3e9090a116a475c5030a0223aa623c21f0442010c61e4c3f8082010c1104c3d8382070c0104c3b87ee04ea616c5030a0224ca254c4a908ed2e265c48324985306841384c27833615724a8c5010a06254223bc56b0492157a0f0c4f708ee0782612c4fd1a99307e27b853903820fdc2794c1787d2122c6ab8d94981f38142aa41f1848606ec0f581f1018530266c3860c97ff122425c4bfd8376352a5fdc1bb04aa087a5ccc13f09fa2faa570c565173118ee113863b0ad62b825f5c69d0c192f862658cbe979b11ec5904bc99a46087c0cc816e978b13bc10e4ba3872e14aa549cd090a49224628d84f28e17122c26b8d5d1b291c0e23c82028cab11ec10145938b26149a112c1bb0449160611d8a92861b363c6f041938caa135a00ac193178a0d142c08479002a0c3423c85671745005623c8193002a14e4022822b11221c0c385825700c1160623c85809603026c51045818326215c226844716010c361868581001e2b22580cbc50ae6064c17c8bc9068a0f5c1cb84c70906214c42d83e508b22c043214bc9832621722a9c48b0a0a154a5e3c1ab1c212f160c98850977b05bc10e419388f2064a570c24907a5073e15b839f039d23c6321862b083d1b9607f8259078e138c2af4193888e064a0e7c5290cda18f420f4193839e159c5ce846103261b943f387cd10da21d43ff8705827e0f8c6dd86e68dcb1b94241856715c22e7417c88f108c22ef41f284590c86181438287bf104a1fc409f850d035636341b286308e0b0f9422c86470c06190c302866908c2159c5e387c7178a0d1438286191623046c5884bc7827e03225e2c7cb0fa21eec2868526977b21ac3fd83e90a1a06ac22c86430bb218c41b381cc91e30be43f183e508b2190c33484610ace1f841a283d7072e23c422687ea97730f8c27f8d0a962706ac286858e8dcb159c29c86e50ab6138c26a8b13078d23c667b88f0975b0fa424586da8d3b199c2eb81cb099e342a31cc483098d073e22381ce88770fc46ef41cf83262eb45dc8573068a0f5c1cb82f9177a10ec3f387cd10fe04fc34e83b91072229c0e7443b887611343e88887027e0324316863909ae10fc43c443b8ae61fac3f6869d0fb610ec32186051bc510ee26b843b0fc92ef622688709773218c5d6819310be0be43f087c7027e219c43483e50876102c430862d0c72135a5d9c09b0e412eb60c98bb3175a218c1a2857307ae0e5c44087cd10da13f409f85290cce074668385d703a2072c1b78cf8975b2ecc0c982f9175a0d142b983d7072e2ee41f2852b0cce341c6f1840b027e113c3e04bb990e613f429486670c82135c21f886a975b217c1f28bb9072e0e6c1d488430e4e21a43e38353175a1fe427e813f03561b9c2ed85d50c66163c1b08d8c977321a43e384fd027e14a43338d070bae36341b781d097671f9c3f083450ae60f5c1cb87e31766378c5dac44f0fb52ece319866d1a8a1fb25d6c51f01760e425d5c34507b92e7e1a283d69737146c160838c973314442ad4ae1844e2e7a383c4ff0a4d1bee09f86e78356072a36bc2270dcd185609f81d089af0fa42458458887b089c0dd8243043d064e29c822b0e0e10f42b38b9d173e1c0c3858b21046a136c26a83c70ab6086c5cc8193062600ec35586b90d921a9c57087050236135a21ecb97008a08ac18085390e0e1bec5cd85750dae136c26a83c70c2a00e401d86b9072a10f237dc22b0a721c1c43386c9068a185437d4b9b808a08ac182830117360d142b983d70e0a34141e380ff0c2a04941db864a973705940b08ba10fc21ae4431886900c2008430a84fd17360f1c0548253069213b442187f90d1e0e6c0d5885f1a0214a2478cd5111e1275628089d4974b0cdc1eb4ba386520cc42634ba186b604041e34b9f8a72092438144a989ca12a25cec2550a32157a5cdc3c709e22b325ccc045066206740304295852a1a0a1e9c3d30abd2e5e115818e964314e45904b938a66145c2794b8f8a3610ca5c5c22f032d2886510852897130c341948326970f01741334b858bda2c0627e8b0096f708bc3734b73846e135a5b8c5650c312dbe00986f696bb08ec26b4b5980261bc25a8c01d001e029200ac01516a12d5e27a856f0a992d561aa802095172a2c2924b538a1208ec2aa4b5180b20c32591c25516452d262b48620966b0d142b984c696570cdc25c402987d213fc0144b238a32158a58ccd3d15312bde11c860d1a6a2a62579c51508650c6e27f831b1bb51a2e345867e95c7122433c463b849218ea570c39707360e941eb838d068220ba56dc34107ad2b4e6fc830c9563190454bc651097129ee243848b1445298e04d873294433094333499d8042070c1abc35709e5224630b85670df91d7e04d871e8e1714e412c87028df708ac29c85730e0a15346be86fa8e0f13d468147058ae60f72381c5670abe1bf626a854c8df7137456646eb8472155231dc56b0c751b9e27a8d268dcb159c2b046db856e107a36bc22f165509a61348a288d3b0d041da83d68d3733f433d4699890e19e2349cc2d19ed1a4631f86810aa91a3e15884148d1719a4306443d868a0f5c1ee843d0d0f048c1e0467b8912365232fc10d00c119565818d508c97004c357463b8ac2157c28a82e88c3314442af443d898e10f40f3461582c2) (ReplayFast.packedGroup 6 0x3a7e1f18b129c3313742a480511c32097a74ec11f07b52c5e2818b169d3713dc1064e9981361faa74bc3a90f053a5628e81ea9d2711d41fc846698ef0fa42428c76895304342544e919c7a33ca747c3cb15e20e526e9c1a1097609c42418dd29d1b04fc1fd4e8b893a092a660c2df198137566ea80209d13145c2af41af835e0732456c8b5115a19ec4584e878a6e1532742cde3074a2a4a741c23d0366083a740c48708b539fe0428089078d39f61a2831e9cf7123c57d498593ea261411e893a9cf3157c0a94e77833605d273ac32b059517a667982370bd139ce2b58e310abd18962f2862503ca380e268837e9bb3380c6ec4e6f8aee0f6a25ecd8509792e065c080df01a631ca5c0ce6f170139c66b280f89cdf03545e540b180fe02c2736c07f01f139ae6cd816c8437045410d80929cd30be41e2421183660842631c08b18c50b361978297059939462388e508be711ec2f94e118b4a160c1a78e109ccf020c0624e59822e031a34ec09b1c010fee34e84c907f51a7634e85269caf08a40ec4e5589e213941c84dd78972375c2044be1904239545f088611cae11e443284891cc61c1a5f0c8211cae110443384fd03f21f8423e885f17c212043e34e579042080472c885f088e219472b84891ccb10e44304e579042396442f8e57088e2194433866d0b2a396e25c807518113966410886709fa396472d87c69cbb0d64185c30b078939664108e5d10ca395c33686670bd608bc0c781551cc2218c057880d1cca2a6472c4e65904208f40f787f89cc719b42ca8e5f097139862438e3e9cbf01d425d4e5d9cae199c683844f1066219c21f88611cba1f1c0fc87e1045e17ac0c7815503de1fe472f823d101a02bc6f188629cbf098c54c848b101a02bc4314e5d90ce13f472dcbe11cb307e43f04e578c1a395610088669c7f18fc71f4e53845e15d41404ab1956211626b4c10d008235a20b8c07b01f104e60b8816d02721192728c3f308cd1b8622186e09c9f0fe45864e4d846e3922011c1310045392e23c863a9c9306b41084e4781ee17226c2cd850a4d39160d6858e9c87159c2464e41836608dc0f14e3f99fe38f60aa818e961308ac5844e3b961a05a45e24b0d88ea2c326eec0cd1c21078629981e08d1f120434740af845602ba30cc4731bb90af62b286188047107415e80229c7315a41ee46198a22156c0ce86189c6f1454253855c9c6b120c25c4e33846215325d7c1a108262eba58bcb170a4d2c7624c8b1c9c63093c1268060998f331c70444af80b601742574e2f807e01141924e2d808201141e54e2b9a1a2b3c18f4dd59b323752714c4e309ca0252713ca43073228ca711c9bf09162702706c1bd02751d2e11c874a814b00d405245e7837e179a6e6ce0d1401326e28f8c9a84ef09dc6e64e2183d213ca0c0c1570301387e1cd83a51375386e0bc827086af146c1ab4e198082010c6914291808a0a42449c23b0472224a70ac2390421384e11b88f48c3b0d4c30e4c638226030a060c11301160302148c291004130ae6318c2b16ea034c6104e1180f202c2631c0cf171a036463140cf819a033c5d34e0f833205d22c5c58b000512ce0ce84b29bcb37944714b3d8a122cf2706c9b9046e25f2704c23904e53816182831e8b3313f42cc8d4498eb31d46224a698a3a3664279492f925e29a26fec239124537e611b89b4851f0a3c0dc4de9811e13ca6f2ca8502ae26e26eac51f06ad06e60db81b9004136660de8d9887130174163438387120e0c2794d99837e0082534c989047a25023b3c7671b31286e53483a51435268e4b18cf31345373e1d2898c98eb373c63a4763846e1d8a6e7c0cf17a924be11d8239125d021e043808909e5373627f8a3c9b83239c11e88f69b771a2c6e04247847619e2122c245048d1d9e1cd83a90ecd35566aa8d1a9b3f0e6c1d487848f131e241d3839d141136664e9839d0ee5365e27e836986d20c3239cc3a507521ce26c7c39b07521cea45bc3a5073622da502c3a5073628124e7c3110a991e263be83990f111dbe49e876f015a273a071c2d501c5363627e850312f5362614782c89aef0f9422c4d7586820bda6aacd5519fd35c611d82709aaf121c6c38d449a970a7c01646db890a1b6a69ec56907ad2a5e6838a9684cb0a941324d3786820f02607c1a1181d349e70185548c270d043094c2784ae309c10e4d19867601825f5c39505820f0a5f0c13f17d50fee5f0840a8483146c27983fb048118c60d585090c6134561aa83fb11212f1e2818bc69a230ea41cd8780955b159c5564d099b9a193a209c6371a0e180c3288271082612ea681c1a11c0917ee0d585fa9a030be419046918d2233fe1f2845a99f31b9c676cdb90191339e09f8dd49993068467a86018c0209c2663cd49039931762808c5c8c0316543004413890608d42094cc3846a05541a64cbf85f233fa64dc35509e5325e2438c0899270be414f831e991b121c5a94c8b9a46346410f4c89834212ea583c4830ab5056609985830b9605622c3cb070b0d31fe24384b898f713dc1f88d7098f306842c94a1994321e6a3bcc3a507521de263bcd890a4d31c627f83e91c1e3542637c5090aa928661d38a18813f142404f45978b2e0dc2630c03f008a014c6cf4c5d87d212140e7468d80261a3262dcc3d0439280e62d839b074a280a62dca190732)))) (q (q (ReplayFast.packedGroup 6 0xe3a710c3530152145c2af8b93022a3b2270cc8951bbd37a60548ae507b9225657880a89127224c44a4ce384723922670cae507b1256628184fd12b11086282842097cf0c147594b3188fa2cc25eec4811bd1253e2b3894e809f013c70c4bdb88f239f213bc52304ed12962b484a48f1311bc73d41cf8a02073a067c0d1019d187629b861c84ef13f413b47778eee1e22104c91904120c8a494c3df0a860c7a16ec2dd12520b6c16b82d317b90b766718bdb05c20b745f34bdb99c20b8c5ed4ce39c42338a77ac47d06820ab418f4b9f8ae62e7a779c2371ddd3bc6271847681c302b40704ae3847a2b8a6e3c4f71b8d3bbe0d98d389ddb0be41a0831e9b0f361c2934eeb8912098a774c4890a0a319256dc3b715b53b9e196874a9dcb2b0c3a586569dc72eac1a284790ae63b8608f8b1d098d3b7e4688e08975715cc5d54e219c4233a276ec2b300660c8a76dcedb14fe122c5414edb890e122453e4d5b95022a1c2428a8488430fa424584208ac70f241e2811509c6158a236c06109420f241e2809309c613b423b8b230ac6356c2364ed986120f141ad80a11daf00d4767c0310c313a761d4878a952f121c54b8de09caf11ac2328d09833612c2116c5770459319668484b88e1712243854777874a0ea41cd8776980700d4159417b98ca05ec6014dc383ea07b405141c5838a0a626d2c16b02751a6e34d862c9a8335040f14c09891230226c2c1b30cb9358e27f8d850971074609f81d088cf0f842648dc308cd351e3ad8a9d89da2ce22fac5f5153934fe0098b6f04c61be268bc0d301aa2d7a565c47d159531ae2bb856f040d129628a84a50ab50a3e01d828e96a300d45a882b298cb011c0bd8c6502fe31aa5d1c29905892dae006801b01412da601a829296ab15dc6f34b3f890e33fa588c5150abd198e331855e95732da45b5817916c9296611b823d138d29560ab8c48949702245aa44b388b6369410741e783ce12cc10e4a498ae624d2523c4731a8d171626a84df0b89285600f816d02e6066c0ae49d786122ae20cac47502d208ac0ca495b88f22cfa4a7c4910ab924d629a8d16892b1b9c69f8b52892712542494709846206e40ec46dd89fe125c523850312b6110c50686dd075607d439346dd892e13fc5238439148a110c50684c90a56199c6838c0a892f140436e84970cae2102070c52b01c216b433746df8a8a3a7224bc4970dbb13f427f8a5909921b7452a8443142a0a94204863316211b7627e84ff0872296224bc4831cae3b3c25384a5092e292c36e8a490dbe2834384894f0a8615142b589d7126a2c4633683a50a551c26384850312b61ae46f84a358c0212ea4e4c4811b99253e767849714961b742808e89146924d62ca84bb0342231471f8d628dbf110c76746dd894a129c2818b11129e2b0c4e486df0dba24d412780609393368c40f494f96221404281894f1b462722588c48309f63b5c19b84b90ca61964334860315822c445d184c49daf15a427d8ac107ae0f7411a83971dab046c6fa4ecf89fe215272bc4ff093a2152525cac7149538ce04d87e89a23026c3ef4a3987520e7451c4bf786820c9a3cdcd110f35179e0dd85e68aa32fdc5fc855117a9388649482df17d1375e1fc83f308a51c2e1f18dd6841703dc10583cb05f21c2a6f4c5371b9b13e47194d93890a12e26bfc47f0829358e21c8a448b233a0c2e4815b01f3164407c4599847a06cc05683a30b3133962e480f7078d319e0ab8e8298330f945e34c0583561a743338cfa8ec711d40b4846a8eb70c2455e474b833a364a141c0850209077e3a58763047608f43ad415183be0a0c6b1815097e70a1c6bf4b4f836a395a566c5c5068d2b2e1f98414943305d4566816e930b11cc57d41bf837e023c71040b383be02cc0a842bb85a20aea17fc2ff169d16360468de8857f0bbc54a40fb81f61074305858d0c4d03ee20e8285057d02d605a8acb01f5109621484249307185c030492992522f7c16c8ce492530b4416a8bf28ef31de450c4927930a26c411b8974912b25c44f682371355224e4498939047a260a449c23b0472249a1c2c985047608e44944381870a0e0427947758eea2254450823d11691dd6449889f046e22a23b1c74b0ec61dd23a5c74b0eb124be4978dcc980333dc4b840df81ae037406f8c1882fb08ac767417b82f605f40bc8c0482f730040bd8c669da704341e34ed1806a029a74dc0331d353b3e111811504393b36395809b0fc91d2e3a5874c94c7298c3f64ecb84722032764c09102053b1e1ce83a7105d37f611d8dfc9d8b01140218a9c9d87055c760c1a10bd13afe67b8d3519e536b601f80431b591aee6d986ba9bb311fc5c544ab9bb212aa75ec03f0086150c2a281949d7705f40bd8c309d7312045904aa9955211a2663c1ad198d318623e8c61055a38ba75bc043008206ec1114dc580a6014402280431b8908860218041045608825a5c043008208a45a54eb5808a00fc1a08322838b007c00e81c49d670d641e24eb1905220b433d88249d5f2a4c6f04ead890e13f42928e3f0cd918262998608988f08ac623816518b5311e0108101188d3aae18083c49d53010c0228aa09d4f08c40c74d278472349c7044677866219da752c2f91aed3a8e2198452965301bc0368b288b37140c2cd86e685cf0b9c2044ea1827e2ea2737c1231cdd) (q (ReplayFast.packedGroup 6 0x1b2c43882a50e6221e42d48017109a0d2c11887eb0456205c0d682e70a0e118444347318d9621c42d48017109a0d2c11887eb0456205c0d6850b07c6163c316844f181620f2365c4470b53005c42685450b5213ec28585070a1e21e4443880310ce129436486cb1582156c0ce8df08b53219c42d88830b5220f400b884d069608c43f5822b102e06b4117882b0e6221c41528b4105ce0f8c43c854b07c20f9443f83090eb6291c0c48483093a0c8c443833718c91cc636486cb0e620f8456d8a5110fd2b6e3478be70a961684184875b0646059c0b180211a320d6c07e8b388e63005c42688830b5220f41a582310fd608ac40b81ad0a96163c269864f0c7a1cc443f83f30b420c245238323134f120c595473191061b6c4d345dd866e38e22d4c22f002e21341a582310fd608ac40b81ad0a8a219c42d8b050bba21c4156843716be3bd4565887909a60be42d4887e8bbb15141178231002e21341158817160a0d0456d834b0fd606b40488731073a1d042ea85dd0b1e187c1f28371168e21fa582c3410fd606b441585070a1e221c4018e39160a046c56d873116c31a746bc4b5f855a0f846bf4b41846e2c14401440182ce100409d4b05846a08e44438acf8a322b02528c3e507d221c44d3c43910f12696184898492cf2e8c21949378906291a492c44f1079245e6a08272858f0b1c1ca45a1831235bc18a8abc8af7132c70043cd9bfa265a14cc49d15f502d60888e88806f15ec2da8146802f005c01b8850802f005c1b580b4820716846ee40b5924a040c05a81b30a8a08bc1158017072e0f3448e8299006e08c449b8917039a175c2fe8a65198e258e0388a10926f249408180b50a8a005c1cb893685e317f41788272926f08dc1788b16924b040c11883cd045608bc01b8017124a15141cb891d12c615141cb83db02360dac66388ec923b145c2af84c5123704443314299802e0e5c11785490a7e151414c48d1846e2c5a06bcb6d01ae307236fc0d516c1191601f818c8b5f151419583d68b4b09cc468860c879b07d428f8017072e08bc2a283db15d202fc0888e5503d50a661eb8513021e0e4c72a8298821f0f6c074810f15d10a6614c82ef08822b3a05ac0370456202a00bc0b50762151400b83d681630a6c2d74017816a0ec411580370162041c00b8c8500da2e52058c3b10dbd005e05a83b10a8a0f6c0748017016a0ec4065837319960f346394017816a0ec4115822f0b4a02c405d80170b86195c13040b18162168e0368b8c81630dcc06580b10b46359473645a5816a0ec42a283db01960dcc0bb86450312240c074891b0b4a32dc1e68c6c9237328c1e68c688b4b032c1b9813314a2172c2d2806d01622e32481c06d17a90f361e680b08c8b02d41d88067087701b45af429b99ca20b411e87f0816b00dc11887df0a8a14fc2a4822f045608c401b829b0c8a1c942a5843b07b6046c034810f02220dcc05180b5103e026c66340b5900e3be46108c45184608ec05a46458d6e1ad442e85170ab610be2af8d3d1dce1312178c11b07b50a6e01b82310fbe08c41d780370456216c392880b0dba34446a74103806e08bc40f4037846208ac117842f02060bc40548037053610ec1cb882d1056201c3ec871f035a026c612443b8a9214fc2a2854b07b60434034429b84560bc42a283b11ded00de178890307620e5c11580a901ee08bc0818231006e0a6c322809b08750a6e01b82f112060ec41cb8231045602a407b822f0206191414d843b8fda1f5c08e8ede853708ac117810305e202a407b8903072e00dc57883ad0a920a6c5eb881885373514612829b0cce13440d481ab1012186c1b887ef054a147c30e843b101d1916399871905361c7201bc42f04560bc448183b104620eb45b780a915e22bb411783530a9214fc1038b41006e1912048ce990e6100de17883b104620d4c11580a915e22bb45a082970a8a028c71680911b3237a4189830f006d240e2a2822b1dee0bc247cc23b04722392477ce1311f90cbe47b85c911cd0bc611887e104562034178851f045608bc21781030a3621a4433882110c21fe42cf8e4710ca0e5c73e836b0e810bc61a983c706a608ac578839507220bc44778353078a08ac5788395052e0cbc01d8391072e03dc11781031c5a08c42a4853f0c9a06a46cc891b0a56199c47c8903101a0a6c4104903872e08bc1158103134e14ac33385eb160a0554025818c91f317ac48e88f91c2a240a48dc42f10cd23be117822b02060d4c5788391072e03dc2178231126e246c48e88ef1c8e23e249bc22f045610bc0818397134a24dc4d389e512ce393469a8cf6926f203414d8e47126d26961cb8353170a2692710c23704212e165c28867053621a2672c239046e20125c2c82b19ca1fc2081c5450152145c2af81031cf511167658820885f08ac22888950a2611046ef429d86a6392214dcb8519c5040e28f83530a9215142dc80a90abe388412d825d1d660f141988af1053a117c0818b4100360a6c2178403088a12b276fcedf1a89391e28485290cce02a42f58e4699cb140c2948667105a17ac6724ef981361c72724ce4907893bde5f38aed07ae0d047244eb386a602a428b8af1072139f611d850906a6152429f85450a96175467e85e10aaa2cf424180ab078a131c72a839305de191273dc1150cc539261a980a915e2) (ReplayFast.packedGroup 6 0xbe46bb8a048c97368c2b48e390c960f5a351c0070ad20cdc19d84b91c62372234bc5191ae62b0411a819d04ba346476a8e38802720c4404856900260e5c1cd837507b6146428b811b1c3e23444a240139062202441a801309f613fc2808d731582120c11a8837093a20e46f9882e802715a4292866d0b2a1a5c3f98013106e14545a48b110cc6120c088869f8bba12e234bc0071b6214646b98ac1046a067412e8d191c72046c6fa881a8d2b120c752468d800e14542528e728d0b001c2888b71049e39cc627809381260f22325c1230255180600384d509b63aac7188ac08b33159c2998c0a8b1b12045bd4047808e34020e1c42f0cad02e60b48bc50ec502560e180b90129154e76e8d2c88bf2ccc276821a876b025c5a743a38ca2322210dc3090eb6086c1e4430b800e0d64185802086ef13b427083c508be35ca1bac0071b6210bc6b942b59912068430041f188ee13542718227078a392c304412b8782145c089c0a90182377a07dc49d0c41038623e8326814f043409240598b1a030a003c64b08a2001a01dc3e90db5004e1f18d510cce341c6c28365183500461d180e0800f044c00382f50c95001e36480070896192a003c1f102260cdc0098011000e0ad405383751bd6192c0f7844f088604ac35185270cce341c00981ef00761b1435e86850d7e1a9c1d480591836358c60280fb18a10dd60ff8012856b07c40038011014e004c0ff8deb16ca01b4618422d88e608b2089c11303e307e4009412b8a0613fc37041138d46044c00981ef0d4d044e32586c90896044c1cb85030a4e199c2eb80130d7a113c37d86c50d3e08bc24084430d7e063c0ff81551bd62c0c6a786c1015e1aa2089c03b05ee0a7c22584430d7a00b435f40f58136353a02ccb67186d015e07b8e2080ab12146444023895a156a009c64b0046004c1d686b88027192c0118013076a1b22009c0f50d0a1acc008800701421aac0098deb00ae07b435380ad1a862d3c35440138d6603d43428cfb0cca33f4333861b0046148c1df834b00261afc02a81250c960e5c1b886b5053e0d046968e39089e1b0436686c503e2154a02bc0f50d0a0474355403986220f12009c0130256105c011839700261aac02b843f02260ddc15a852b0cda165401c8af300b2120c644844300262d6437686d1002e120471f40598026015c15a80390cae1ae201cc01300ae0ad420b843f06ee00ec1ba80390906121c5c783f908861bc201cc4430071015e221802306e6148c07a83c08073148c011839700261aac01c83751a7e091c11a82390dc61b640dd8e948047004c355805700b20ddc34686ef0256008c19b8d830b321ba2346c6ab0026015c02c837708a2110c38a8023066e360c38085998a02069425e43778de6110c389412b8882110c37b40238026015c08980230256360c15a437588861be215ac4430dd104ae6c18700822710e422586ee8047008c2808e630a4d008e095850100ae03d401d848302260bdc14f84430d2e0e8c5fb86ab0a4e199c68380570026110c38682b508120f9c0118c69176d044e28085270ce2180c291805901ea004c01d868d08a62d640898af307f21b4437c8433015e147437185990db104ae28080570c9600ec17b829f061a110c386405980ae004c21f844f0ddd015e02b86c908a2192a02bc05701ea0ddc346405786ea03d402b844b0d29015e225837518da1c3c02c805682271aac01c81a1170209d202cc0f500aa0ea402c81250989016607a805500720044003812b014230aa02bc41700b2015c38884b10912044c6c186fe98db0dd4009844f088e1bb2387c0130de6112c3874c2386ca3612357c2371c3633ca1bbc05500720ea4705812518550dd66a5864b0d7200ec6ba40f583ea03d2089c03b007236ec089837506ee31f21d9c4ff090a361a07ac01301ea1aba15acd910e1904a6240819681eb00ec01c80f507661aca07ac6b918da1a9c1cd8cf70ce2180c07a83b70d5600e465282b518e503d60fd86a718da113c61180070022029c02a803901ea046c0948c7108861afa638c6ab0d461b140d581a1162e1a7c11a823b046e1b343548ac3015e1acc360834b073631c2636c2050d9131a6035806d1515308e1db86b8984315cc60543b5876a1ae260ec3e3056e1024698852e97872f0c70e8bca981711ec6e64af380760fe424e8af29723291c1bec4ed1665044e01d8039022507c625a854f00b2015c01c8417091212c40f8837d17220bd40378c8083e300ec5f682f500de33aa089ccef06fa320a045caf10116358408981f088d71194235819b1cd5230627b8539183e267232fc39b11810106020865e97ef33a425b8cc492b314044ac4b95847a261a51ccc9b1ba91e6e51c879a971b15a471b435986b60d640104b8589022fda5b7c10f072110be2b4842e96db3b4420a41798a4e199c3208d8702f2116a5afc07509712d1e27f8c7696831d8c1988b0c965708bc11885a91052221440a8af70fd12c1609a815a812b04041ad80948433045410c8ec8853701741a340b181620a6c40c4b039aa22c0c624495786a60e423abce330e5d0e761ce875707361d3a1cec39d0752255a56dcebb05fd29461308c3d191524961548e048e633b6c6ad4295852a19ea365c323013a0c7a2d4c5a9124a1cc443c86cb10e216a452883e510fe1e24184885a94a3))) (q (q (ReplayFast.packedGroup 6 0x249e28a8374867f0e6c3fa42c1867e0b042e1cac3162a195a160c2c11586195c1d685c3072516263d2875304761daa03fc58903ca01fc73885be870b0e14493495589fe25523d5c3a90f552cfe19886ca92e306d460b48d991b225c21c6c4f107190ad608b8392836f06dc15a49558a02140c4aa4b2787d22ad655a86928d5f17ac30186ae958f2b1c6c6421984322b02592c4f708fa182258ec23b1a352bfe05182fe95e71b0456146f78a361bda539c23b0d2126ae4118963101d23664f68a7311b226ac578c1571d7d158e29c856310652b8e67b86710c062d740388d70959b140c0d58dbe956b0d9c5e349a992c626a22f3cc630bce07aa534c71507b1296604380a094a314644684a4b84b6126c7214a3386b20f12517c1bb182d28ae73484d683d30cec1ee40bd88fe065a02cc1e9017a0162512c71507b9288e6998086943f146450d4a1d87363a5a50dc25d0abd285e128825300c11d1e1cd83a90e8d28261cd8e9c85530aa418f4a078c5e3524508442f8ad210ba4cecc6303d525364f48d1b13d9252e1158e3a8c7318e45a948918a72158a1aac6e9112109061aa8240921f252c487894d106a1f6c5cc87c0932b199467e86670c822cfc6618d1a931b0214050494d9076004c487899d0cda20d41e68679044e02bc2408e611071243e1e68013143e2534281894b121e06ac74688bf06be02bc516836f0619252e0fc867990360f343f98a051076183433886030476098c2418489090e35c40d087c1106e393c41c43cd907a015e02b83cd0cf20e5c41983a9129609ea33cca050fe60f3402b8d450cce202411e8679090626544c68832932b17ac3e085c91d06055c07b81551072351c418498d868a19524a5c1231bd90f3602b894b140a20cc00983cd072e206c2d2811b1bd9252e3f98013107e20244b1881a871f02a41a9838f15d9251617c8aec8dff046c5d5438f878603041c9838f0586343207ac3a901e9119e0aa8466852f121c6bb4057802620c402b8a33143a28bc4a589950a1208f437f85f1052d1bfe34185550cf6346c2418a25134a28aa14bc23d0a12172474180f702aa02a46a38a0914560d2c68d83e51b0a19f202bc831144626340098057072e0e6c4a286ff052e281a37fc23d09fa1bfc2f886830aaa19ec68d8483142d1bfe2e480f701521bfa4a2c397052e25124c6c3970736263414bc0a915da0a7457882970725015e1cb899714360ea402b8e6f0efd288e4048a23140928e61fc875a94471fcc41d823d0cf2120c6a2866519fa13f45718d1b142f20dc4d28838940b004c41f496399ee2dcc338860312c5015e4a689c7073626745058667015217ac02b49d7834235624cec5270c1a140c4a64983834235c21e6c3cd12620f3452c897e879b0f3411b8dfd12991a7634e8afa82e7366c0b9496782ae33fa468ce790ab923062b486e515d110be217855a917b120c6b9474b8ac204440d3471580ba0492389cdcb0d811c4625685608e1f2e04647470d84b62e32384c1a11b0d1c0627684f112cd004e0098832856b2dac0ec401380260ad40f888308c773bc431d83c48dff20f41cd882e8083159c49a4007800e01021acc00706b110be003842e8df3001c51c46f7800e230237ac00714a11bce0038ee48de3001c77346ef800e3b8a2fac0070be91bb600387088dd3001c5254241800e0902249c00709251b8e003874a8dc3001c4c146db800e311a36cc00714d11b460038b268d9b001c4ce46c9800e39ca362c00718b51b060038e308d7f001c6b446bd800e2c72148c0070521091600382448373001c0dc46b9800e346235ac0071b311ace0038c3c8d57001c6be46a9800e362a351c00715fd018600380608043001c01042b590660ad422680070d460ad46d98ee28d4f095456146a380260ad42b38831068a0f5c2308b9d0255158e11484f912b50ad640d88331076158c2b284f500263ae415a41c3800e14441d781c28ac720cc40d80130ac62b0c12c8257046a20f42b48013173a001c35887f31a320f7408d8b168ac720cc0098835105e1a8c2b18569069620c441e883b103620e4280839b07ca2e7429287f30cda19c45e385950c061f6c5ee87c10bbb09d467a811b0bb91a8e11582290f8220f434fce8d0fb5158e23985690a66153426d8b331061004e009844d1062004c34f883288db001c2488ab50612275c09c856302c611b234fc00708f2159c6d8834508c22e7c5d586971dc20f0209cc47909220c244eb8a47027213840cc894e8d3b246421946978a2e3862342cb251ae5180619b8cf4802720c400986011b621a12300c8330c0220ea325c30907911806009883110121444560823506ea0ee457084830aca192c5ee881b0e4218043ed464b90360ad62888ac1046a2b8424182b50f8118060d686010d3a046c328869e8c0306b45b04013802620f2109c4811a41004e34b8013106a20244188a17000e368c4a481b30ad61bd429986010d1a288c32583e3067639cc7188acd09c6158445e83c71666120c07b821314511a5e4048013106220d450b8697072e0e6c1ba8517140d1a5e00389c30dea1a8c34b89488d472b1c67b86670bd6388467980f702aa0f1c6a3834914520f946c240139066001c41a88310ad236c4009868d0c960cec3518e731c62194432984e309f6145c2b086410cd22ccc1e284830a4a) (ReplayFast.packedGroup 6 0x270a4b4c447015a1494332862319fa199c3208d07069609fc4b489bf1bc6279a4b4c029056e06a40098057138e08a460b495f8886257a4b1c95313a1257e2278c2d104a20a4292866d0b2a254e1d980751b2525462918206929b0fa458940118e5a0044409489992a63a3444c491b94761e9c77989ac8d5321bc3e781d10fd1073e31185e1104e1cb443a8849015a0adc1bf86a9099a08d411d81cf1102120c48d46958d2a131a49ec8010fea00ec3fe492b8b2a18f4242803b19121f0a48dc5690ac1243e130812e876b25b44b4896b0076254a008c3b5002123662b489c8919b145c5bd489d8a46243a02bc52300ad1e2e28b842e8f0714dc32d421989ca0862116c535045902e611580b88db7145c6c046cd8ad2287a040c0811c21189629c86cc8a1f143c312422184421b6a362cc3f0d8900ee285803a8ebb15a44c047018fb21fa453b87ec86ab15cc5e6434d87360ea43ae418389c61c0203fc1fb087e060c03f834d058b08c424084f90c122d3c42882c503210d360c18231036e01fc5a781f903da10e42918355069919365f58d1286ab146c24081b5169614e411884f9139215e43268355001e0eb6025803517110d5628d853901420d5400e80850106322c02e8ad31a260eb41bc8c03063d1936240853906a602a40c884f30182012c01a8d130b170de4193434d92b2149c3328cfd0f162d3c118878318620b140c887f710ae29dc42e42c58902226a0c8ce7f014101fe0fc8443087e060c0f68231087213e420b84811b5a174c0cb81b702ea39dc025805b00be066403f851b058a07640c880a10dd200742c5864d07290b1628d84ef069a06e203fc48103da08c427c82c50c1201fa44dc04b032d0b1629181ed090236b448782310ba6065c0db815502ea016c02f8ad5018e012c291877712b2149433385eb07821204118889b03b2028400e808905660b1416e8313078a202c3fb8e911d0606cc4f68ca313f5226e0d481d5037230ac5f381df0f37083c405421989e208641e3478b92b2148c58a8a09073a367c58e8766830710e421f81fb03da060a3c2c44307811e0e58a88290e5e2004442811d16b910ce1f2830d073f0d942c74183873e060c6c6852310de110c4878e8510f90e7e0fc8183073e21942198229169612940da85150ad2309c602806088672c5428a852308661d3e4938d37123510ce52d89df12be267c57888cc873f060c2918443121e0e944328183158e149433385eb08660e7c0da8b64886717ac1148b64873f060c2f585150a6613e40ec8b6919022d920c1c1ed03050e3e1d2839b14150d361618432830707ec3cd84430a46243c1c784170e9e0e7c0c181f912b2149449e87ff0cda165424389951272322444d4247848e33d43e641838a46243c1cf892a808f33d40d0833704e208d41a6815508ba011c0c1439f92b20e7c1d5878b0f061e144ca860c8e9f148c48788d903f225643a785250ce2180c4a8889d0e9e2534152895913ad236646c874f873e0eac3c5875d0e9e1cec3c18785036608f40ab848707ca12ca46cc1f911b1254634c8d5703461dd23cdc4430a46243c1c7879b03f20e944958d450cce341c63e893d9a8a19c430184fd127a26543e68983104d24f66a286710c0631dc46a898313d124ae40285030a4a199c683895110e51e6e1d281f90f352276495893d113925366a2866519fa13f4449894d0d3226a246cc8d912c625dc3ac82a517ed258e28185250cce19c44ee860311c231b44fd479b8a56199c683879b015203dc4b189ab18fb1ffc6f187fa935717ac2e489ab102627766838de292c7341c46c89519bc622023cdc7f710161e6c4b18c3d13b91e6e28188d91d0a22021c7c1ed03f207ec221838f0f36254425281b50a2a08a42b48c271696301429984f91746004c29186b9078231f416e49a78782249a4a8c9510026217c74288628f370e3c28a84430f3615a464289a70ffe1fdc6b9891b1582198c2418337022a12e41e4865105f219046bb8b66934f140c292866d0b2a35cc4d3891a9947149433383e51d5e0d9432e4c85874a004a4c0c6710c0619b42ca8dd2871f07ec0fc8515088614cc4c0838f18fa32062528229036a15a46028b4b0a2a309c32b853309f21ae4351832115a60d4c2124c7d836a13e45b48b4e871f148c1c788509303110c3cd8569158619ac05a8657090615a400983a507ba14ac19b89808f37105c03f43df872e0f7c3cd4c7794ee208a49ec93d18e306845084c6d834209c46b88df898b708e434c4c4f890e361a623cbe710a130f628185250cda165461bc48716be355a618c823104e265441642479ae212dc12346a9815a380c69c425984b2095c3544c0584b22c424ebc5270ce2180c33285e1061a209c60289d71025301650489831b1d2fde6f086330cda0ea429549d78a062e6c75f82371c82275c138491b8ad238e448d8ac0929b224c4a6407f8ff220844068503046e06cc29386670cca17ac2f08cf31c4201fc7204bc5930622025cdcaf1046e1f0c7778716971b05546fd4b59875a2d6253bc487048d29be2a18545031d29ae5378a6b14ee2e06245824696f70eb421742c1875a170c1608a6896cf1fec43687c9108a208c407839b15e12d96400887d0f9e20a436988148277059409d4b61873621125acc3531735184e2bb81230c252c561cd83a90f0d)) (q (ReplayFast.packedGroup 6 0x2340c885030a4a199467e88910ae611e41a2863911022b0c71c80b50cd50646023886281c7140c02381910a49031e51180a0811b209c023c5030022011c4a8807f011a14943368595018e0a3407181cf14ee21ec02a87d28577209440d83391b25031e046895100fe011c008852308fe0a3406381cf14ee21ec1da8b02851b02344a8807f002220a4412828d103d038e07182bb059f195c2e1832d0e2a38e215dc86110a20a364a2831a81c7219432b85c308fa0cb459f40c7802e10e423f84f70c12112c167408d888e011e28180c701c614943368595008e0aec03f882310de1f2402a886a808f140c07185250ce2180c33685950cce19042e78d070cca031c0088de31bc2227414f808d084610cc0d982c100fe0dfc14681cf14ee1f4c023881886ff21843e3805510c90b0638086a5119a1f82046c50301c6149433380c70022023403f860b1a0e378c2d6889c811b140c29286670bae02343ec40e381c60aec03f82c10b46208a160c0e3057601fc008885f10a6113c448869681c7140c0718e85089e158a071c5030a4a199c6838de308462ed2063c0e3018e0dfc03f8599058229ac53b8872858316641bf807f0a46114c2cc837f00fe031c008885f051b0a34160459986fe01fc06380e30b32168e4358b8110e516662cc837f818e0aee67b86670bae37bc69d87e284ff148c22940c781c633dc3368011002e140c74285a300fe031c227848104fe33dc336848109f2005c304837e828700bc2428b471b26107c09981430575168e2118cf70a063a1433680170fb6120422787e91c7e121422187e4884733dc3328503077d038e4118011002e140c211807f0b46182c23d844f0a4a199c3368d071c7e378c071460b905230f441645a38846004428185a300fe113c2d6c6ad058220822d1ce850025108e28185250cca1f641dfc1ab08650b3e1e18851059e3434576437f90ca218424085ba851b014c2e1427f839e29dc1468e3e839f22145c0887681c7388c4e3408d8df61efa008c08d0ffe0234424801106fe038c03f8955011a14943328623039e1cb44aa85250cca188c2f08523015a3bcc13f844b0782111c1df82b710e90efe45d899314522d3c0d08e6718e5073e03f876f13de09fc15b844b1381038e1bf807f011a209c1df81cf0a462554292866710920d2c33785ad0cca188c2f0861b015a09fc2298423169e025c071856288470f3415b891a877f0234396808d06fe01fc4aa8525104e19c4301844f1a5e21f20e7c77b0f4e1e84152802c802302341bf807f0022255429286651072073c4314011811a0dfc03f89550a4a209c3328cfd046213e42278011147628fc2608a410902182451b4011811a0dfc03f89550a4a209c227866519fa08c427c80110f4e1eb426087b1090218243cb4011811a0dfc03f89550a4a209c22786650bc233f477983bf0022046c431834107b10efe11884f90a460efc43a887d09021304304888086ff02343ff808d0a56064633385d70fce03964538d3a811b108c072808d12a201fc4aa85250cda16541bf85a3088e06444aa85250cda18f449e45a386fe254403f89550a4a19b431e86670c820234072847f088e24f44a3894918920ed60aa8ea686ff254403f89550a4a19b431e86671a0e023429180e507820dfc3f98de3173e25921bfc955113a3a141da4191928e225c02a8948811b148c07283c1084633dc336819112a201fc046860b06fe212c495884686ff33dc33785ad0cca188c2f0866d0c7a199c30d850303ba0dfc53b85a310f6215443088c11021168e67b86650bc22bc4779873e86ff0d2c3d48ef3015a26bc1bf8b4f012e038a0eec34b0a060772046c9510b4601fc0c884230a4603941e0860b19ee08c423f866d0c7a063c04681550e46212c5a388468e4702b4397803b0e55182e41d8765106d168e4a8807f0322148c0728452818f199467e86670c82004c02b883f12e220da062cbb30fb5023623f8ea70b4603140638d611cb2023400d805b1431168e2d18c728323111c211819112a201fc67b86650bc2140c0728b9b0ac6182c5b3889110bd182e29183c11d5e0a7c5cf847909f22034428853904522a3c16e8e050591158e2b18056832325442118cf70cce17ac29180e5078208c423d8e91032e237c02584f90462256c406885103222d3a072c42301ca254403f89550a4a19b42ca844f0c161c5e3fe87bb00aa2002305c44f12a201fc4aa85250cda0394118848108961ff440085bb0ff50396072872301ca108c3b6844f089601fc67b866d0b2a182c423884b00aa1f0a305c2310902212c42388450b77121471f4143828616ec30540e588461d2403f80e5089e33dc33685950e5e1cac02a8b470e2e05542e940e5884604740568cf70cde16b42818c6901c91d261a5876d0886112c499874918321e7a499c3e9178e1c623b6c44f0846110c67b86670bae17ec3f487e50ecb06941d94423985a14943338d0712be108c4988de3127210e44988933185a1494336863d127600ec223893e8847148c211807f040d108e61685250cce257c33685951a0e108c4dd89cd1bc6272c2238962884730b4292895f0cca188c336863d12a61db43b2834b03bb0fa401482b70846077413f4953985a1494332895f12a2188c056896904fe254c41240e381c60dc24a9cc2d0a4a19b42ca82b712a6) (ReplayFast.packedGroup 6 0x264027801101ca020433386711a0e180c6f0829f054a1fcc1db834105ee113c22182cd1252046c3f887bb04ea1aa2072c04f01ca14043fa40e5809e0264240817707ca149c1868d0b0cce199414f802f0bae19041b782a5054610cc3ea87410fe606c477680e48133013c3fc409587d23912040c5270a022264475404f8132020402785030a4e19b433885950c0602540e787cd03ba2f1443e41cf888e073a0eec5dd10f9073e0e78081009e1f9c43680e39d1a1f32065c23d0cf502060e78177009e1f9c0408405012a026407180cb1025038e28185270cce17ac2cd81ab06be00ac2d38cf28197140c29386710c0613dc1158355164a21f444081a51ae102660278862812b013c4134081809e004441388630fce06ac28185270cca178433886030cce17ac2cd835f0056032c436813d012a204c11b8cf31c8209c40f28d6d0832172c1f180811625025628185270cce1f9c0d5835f0132166c09e86c30cca1784683802b04560dbc204802d10ae0f9c43a857f0b7e025444086271a5102562b482190a2a129461386e500c1013e00880e3048e077402780950762140c293866519fa0a3464683610fa61a843c5428d8d8e1e2c15d4095809e0774123886506c21f1a027c01103f60044071804f0902005c0ee8503048e149c3328cfd0cce17ac04a8b2505820a346468e9110310b0600880e3048e07740278095002e2c9428185270cca33f433385d7058232343f686cf035634ec42e836b06ce0d4c5768bc700520c141f0887b0d1e1bda160c01101c6091c0ee804f012a005c59282bb8a06149c3388603110a056611d8d7100e2169204ac481002e02540ac428d8a06149c33385eb1d22205204ac4f70a06149c33386410bae148c43287e110a2318475c8d3b06a615e404b851715da025460f82f9060a376c01082c110c1013e00881fb03ba091c0718011051a0ec402785030a4e199467e82bb10de323443942bb8a06149c332843306d206ac380404f8902005c3048ac3009e1e2a0eec4470022038c0ee801103f60a363f0819110bd091e00881fb048e0a3416785030a4e19b42ca844b105210e415d42cf8a06149c33385d70f7e208c37d87d8851b038c123828d1042005c59285030a4e19b4332859519fa112c41482bb105a0fc440f8d1b0d1e2bb411a80b1060a0882160c3f10d1d0a3607182470a06208c1868e85113a0da41b78693058107761d88b9e81c700440fd80e282b3140c29386670bd63a4440640e582b21172071c0e301ca0a340ee82ad874a0e6c48641dd886e0772146c0e50a06149c33385d704f70dac69d40e581c6039421c81dd8a06149c33286230cda18f422587dd0fb607743f240e581c60a34072801104f6064c21c85030a4e199c2eb8d3b0b360b3c1b0836283270edc21b82ad1dea0d040c942cf813200ac20282ce86c7140c29386650c4619b431e884b1076077443b43618a06149c162c6710c0619b42ca8142851b1f8407185030a4e199c2eb8d3b0cca10e443083e906ce2c4a13dc44701c709ec071828d07362442146c50306d1038e0718b6084f70394008828d058a1f8c28185270cce19b41f28eaf053e0d841b287010fd236142b4827b0fae12041158b211c7e135458343618c8215cc1a284790d2a2f6a162c4230a06149c33385d71a76166c0d58361058a21bc53b836710e61f240148569130214546b542c58a06149c3328cfd0d7615cc1a2847905890d8628184230a4e199c2eb8d3b0b3600ac0bb8099059f0d9c5e383ed07de00da162c6390dde21ca146c7e10846217a13dc5030a4e19c4301866d0b2a1ee40a1c27500e633d2072c143089610e428185270cca188c336863d01c9091e22381438286073e0fd801083270b3417b41438a06149c3338823061a0dbc0a141918a06149c1df866482872ddc3ec40e5903620740ee882480230044072872c80230044072871a802300441cb8503028603940c885270cce19942f58cfd0326073c36987270e3a1c944608b9f0e662c7439741cf88961ce20c9c50306d21ca20a1c0110a4603940a1844b04f5050e0728143046213e400887270a06149c333866d0e520f9418683611b0a1204304871d06aa1ccc730872e8323039438f41438022039438c85030a4e199c2eb81ab1a76038c6f7852304f610dc1b180290e55038e28185270cce175c0718d3a81cb0ea400840e386da0c3206ac5030a4e19942f081b3046e079406a8b16816b14dc610407f88620e52023c4e31581004602387ff00fe10e402380b50022039203fc047016a0044071807f01cb0394295866d0b2a1c5a072c0470fe1038e29586670faa1fec0e887ba816b111c023852b089e199c68387fb1bc61fca008c04701ca254403f8011002e02d423f87fd100238f458140b5808e03944a8807f016a00440e3817706e614ac333866d1a0e18f42ca80e30ffa1fec3fb856909fe0fa46f080c915da050c17c819312f503964a880b5008e15cc071cbdd0fed02d602387f8811b026c5eb40478022140c02385250cce175c05a808d01c603943f3807f03220b3c43141918a06149433886030cda165443e82471101038e0468047016a0044071807f10c613e400b85030a4a199467e86670bd621f40e784811d2218240c841cf8a0614943328cfd10fa0b1444084c110e906464d684c1136902d6023801101c6))))) (q (q (q (ReplayFast.packedGroup 6 0x8a427c84230682074c4c68c8b043e348c02e859d0d560f620e9c035006210c20dcc443014d05ce00889f9128222cc6338988828b004447189b9150e28044be8de51d8104be10e82670253087408a8d22814f07f405384528233343433a8464821311d4753410580be05145de40a783f207f40828b4f04c2029c1ff81fb09f202c40978109023213c40e9812906f211cc27c80390b4d04a60fc81fd03f60ffc05381050212046427783c102522e3c42d8b5b015212bc577412983f207f40fd83ff014e0414084811903a613c45a78261016204bc1e0851b09f210ac0dc81f305da00cc094826102e6205c441888710fe32c43e841f3879a02c413082df03b3220c443848710fd06e61e08b5b10b504665a78261016204bc1e084f9067e046417d84248233146c5c784ed0b3104261e0851b169e02c4008810909e206a408c839716b60e540558da10fed04665a783c1016204242158b4f035200441fc80b107822d6c6bd8155072e14ac26b866682130e5c00883f9169e0984097851b09f20764279833f07060d5c2a5854506a62e3c5528109093e04641ee811b02bb37d440f411987a2046435c4105814e0ffc0fc81fd03f6041201cc03906f104160eb81d509f2091c1e0810504c20f34058812f067e09bc1e783790af200441888aed10b504161e08b6b03ae075427c853916960f9c19f815d020a002c19c41058a3604142768394820b14e428d84f3171e0d4c257810482bb075c0ea8b4b0a720f045b5824709f20c1401884730b15029e1ff81f903fa07ec0538b4f03e613c40e9815d00220f340588261064e0efc2d38be7078a0a7448c415d89de139427883cd0162098427c84731b7a0afc0cb804b03720a3c0ae842b077d0a3e2728319051e0e342d142bf88e60984058812f057e11aa0f9cb4f04c20f3405884f903b208c40f9801105ce0c9e42d8be7056600cc14e87771976019c60942e7825e0efc213842d0b5e2e8c17d84f283e709841e680b1025e0fe41bf82bf130a05b421481f3001a0a4c1df42bf879a02c41308309057e0e9442d42bf9976019c6098313062a0d82053c3ff03f607f40fc80a684831ebc3d984870f6d029e0eb81d509f206dc12380a704c20f34058812f077e109c2168a5909e60024018824104c20f34058812f048e0efc213842d14b200c404384f3001e0afc1738a9505f70d4c42d42e7879a02c413082470b5a33841f780a90eed0afe76c885a8483004413083cd048e02c41df812f001e3b64239835d0482343c1c58326814f075c0db81d509f2071c5a583ed107a0f9c29c8247001e105c21983370bba173c05381771d7212041ea819700620c4c19c8777057e2dfc00e8131029e16fc4f185b7004a0b9c5ef40a787ce2f244c680a700620bec3bb851b12ae216a17dcb7f05f61c3c0bf87d08b9f1ebc3d987a30f6e173c54b45dd848e216c5d08ecf0615173e15287a2886714e416e8427086609021f6c011015e0fe433c8539048e11cc1f6824107aa359c008867907ce091c30c8327874a1c9417d80670e1d090619382dd063e00c412089188af313e40eb83ec81b3036462243ff83fa07e40fd857909f2173c11483fe8b9f1de41e182610162240c65d45ad84c202c41b0456391260a941c2892f03be224c60d8c5307562a4a1dfc5ad0ac60efa2e5cde118361e9a2d6cccf179e0b6c66945a78022216a2d1c777071116661ca889510b515fe40f87f71d7e202a2b1c2e105a62f4226bc5eb0f3505ee22783c0829325043b988b302f6274a0a2c05f170d00060a2800102910dfe50a837e85bf2f6466a82df19b912160088731150227cc5a9897282db11cc55e816d08c90f6621882f307b110de1ac8b328867150c1eb4431868211cc19344238af20fb21ffc3ff10cd1066008886687ff0fb400843ef8642349413743ed8a6a196a1c4ccdb17aa0b6466c436186c22f52163cc8b00ba0b1a15ac6f507120ad2082c10519150f9e0608661043d0efe5ea82d519b10ed61ff837e8703371437c437f860e2af21b9c3a90f390da676c885086c70c1c550436199b60b7c669433f884e0e0219cc51b01421ba452c8083084e0e52137c33904de0b5416f8cd6867333445e782d9199d0c1629a83f904830d5c120802085f7301c68b8c0c82f702b40bd426f97a20b445e941dd84de077217bc475171505b60cd816c854700d452c401d85462eda007c01d001e0282151ccab05aa32b2093c05b024d09be13782a285cf0b9c169828505f62fba173cbe5050e0bea167c48718c90b062838bac8577112400942a394f628c2146c4851abd09a6152834b05cd091e01a8c03003a02820eec269145902ee28f83b10176255a0c9c5191ae505e668386411bc2324c6bb409989fa0256243817881031b34252870d00c1013e5f386b48023013c3ff804f00220264040809507621fdc5768d9d05f21e2c402843909fa36dc32084d70ff9025600881fb009e1fc40408099002202540c981dd10020cfc3dd87f30342086619c8316812b013c0408095067e14ac336844b087218f449e87f2812b013c04084f7013200441aa80e5086a256429386650fea1f543f787fd069602520eec447010103966d986ee810300440fd8081009e1fea040c011009e026404083b10fee2e7c6ce878b01ca1f540e7ce8d0f7503962408017100220146cb8eac8103) (q (ReplayFast.packedGroup 6 0x10fc08c8805103221cc3e9887b0e0e2ee433386af0ce10466000808301121bfc2d24089823207e4044411983f220b40fc87f103f2028400888070232084407b8e8302aa351c40f411989fa171a08bc157033e17a2084c603043904160aa80f71a8d020e000844f0142020c0fd81fd03f21de41e6812d04c2158c1e18c9100e232ea050c001088e00044488105169e08a4000847b032e00c408b80af010606d45a5853903f607f40fc84f9001e26340508403043e021c290844f07860ad2082c08303f607e40848119036a08a40f381b7020904660848229000213e425f89348213000444881fd03f200040848418810b2f240428282821308a427c8a491722214205ec4c3191d029e69181290505021602d816f0251020e21f800183fa07e40418011110607e40fe80830022221c0e380a7080a07e405e826103fa020c008892f010a054c3988ca1021205dc00085b50b7a11fc0e981190cf619f42f586411d4e32a40aa8c49029a33cc4d94109802224bc0a2811d021219ec341860304e206843e8411d802227e44a08173090e14242d54109802225cc24288db0476340a05ec1fd03f2020c0088887017a112c05340bd969e06d411481f9010607ec0fe8085017a00d4084411782ca174a084c011131a087c691823502aa046433d867d0c82312443f40bd810607e400881fd02120c9c0538b4f03f6003c11481b7010607e400881fd010a1cc40a981b5022e04746bf80bd09da1384018898d1916087c163805d02220f043bb826d079632745fc8c8301a61e4208ec0110e622f244c6803102321414632833701c104660088878821307e40418011011307f441540858872029a041c1fd0106220c04181f9010a07ec04487b5136e27fc4bd823703e502260fc80a70872314c29386670bd6020c042826108962b2c1f9847102320a7c0fd8089057e098c2418e5102aa205467988008113149c33285e10cda183c4e189f1127e261c3b88db5047a06cc1d581e3083a0b9403a8cb8810707f4041888703f207f40428083014e112c21c8acb03f60224497826107e611c408c8109046202f418a8e5700ba024c42d41098fa206846648bc119720b6441e4089925e0fcc238877313e625044c4867b036619fc2f28d3913a627846fb83091cad020e041808903f2029c21c8c530a4e19c430186670bd602141f984711596047411880bd02120c540aa8e5700ba024c4d1411d81620472041c08903f207f40538439010a112c56581fb0106314c29386710c06199467e866d0b2a3aa41f982b105561bb40dc8c89126e06920dcc7750cf61f2a0d2c1a11422202a041c3f308e2046429a84f9006a028415180b10106148476c8263090639441c98155072e15fa044c1f9105a07e4042826f103d02160fe81a51106069444281f903f6029c56583f3036a369421c8b4f006a06d411480850372098a042cb4f18a6149c04486710c0600d40da82290906118c1488085043e08d410ec2df04e5022601a8ea9043a02240428b39103d06960538acb169e00d40fc83f3036a36940578ea9087207f40fd81a5051e0874044808516722992147c1f903fa029c21c8acb015e2d3c1f981b51b4a069414782e705da32243278cfd16a6200a176c1f903fa029c21c8acb015e2d3c1f981b51b4a06943e842e7891221e2147c1f903fa029c21c8acb015e2d3c1f981b51b4a069441541b9846a263410f41a5806a3aa462985270ce2180c0d2882d037206d41148085043e08d408e421d801e00820d2c035036a08a4754821d18a6069429386710c0600d40da8229090612242318291010a087c11a827103421f2a0d2c035036a08a475481a5043b098c11a821f010a06e61558020834b122441240a7837207e4053801103fa1cc40d28261125e054c65e806d17b106960dc81f9014e00440fe8731043a174c0aa81a5150629fc53a89fd12f22a1c2828a72834b07e40fe81b9014e08742e9815500221cc41478a8514f2280467f86410ca2069425d428f83f207f40dc80a7043a174c0aa81b504520044398828f05ce0bb417d83278476200a17dc5050d2221fa176c97314fa142453942e794e229b44b783e9191a3574740428f802227e44f982e70d02165414742e7982e0a763208651051f397c6c9421d8022220c008888703a6004443c887f10061f446468d2b00a9074e008882a823b09c40d087d2814f074c0dc81f903fa029c08e8879110e24bc23a82311106141433d867d0bd6087440b8e911005087668389eb07c60a7460d411d814e11d411881d3037207e4629811d0a4e199c3328d070bd6087414788191d222012147c9ed051e0f8c1cf8c1a843b27d44d88e9112e904760dc8c53014e074c0fc811d043a12240588262843b07e40dc81d318a60e1429382630ce2120c301821d0b4a0b7e0388270843b2e444ed411d83f2087429386670ce217ac301811c857f08e411d892c823b11d411881fb057e3a44704811d0ea90afe0fd8761125a0ea4571421d927e261c6da84831722277a053c1fd03a606e405381f903f6087214ec94118462622147c98b0366250a10ec21d10b6219c239830906821b2a10ec21d04de21cc43d802d10d20a7c59d426f8162099e131824789062e4210ec0b1103e1fdc39281f3823a2c5a0e9c0af03a5045e0608c8b022e087a0e9c0a703f607f40fc8b4f036a) (ReplayFast.packedGroup 6 0x7f4141ce8d0fa5087e02b8095043d08b6746889e843f1f84071885108da21a204ac40500ae372c19c834517ce0d5c04a888103f707ec71c4095868a11e41848d2d089e3b7202bc0010c1a08b404a822f0cda12047308057043e0a0c432421f8a7208bc2408da70be638fc0b084830caa0cf4547824509ba394c003821e80af0a0c04a822f0c1a19b4240822d1cc2199c6838865045e12042028e3f090619541a18de300ad0a0e1168095045e183433684811cc2199c2eb828303fe0c82141c22f09020d14141422d800208b43f3860d0cce175c3ff8d3b040707fc4534095845a080c000860d0cda165404a87cd0f9e0d2e2438b5f192d025630686671a0e13f45cc87e70fd20f9404a80c8840700041a58479068a0d74241820286bb0d1423c822d0c1a199c0bc80e30fcd0d5e1a2870281730c2422f80b8869b2c245a08244845b08b41a5c26b17c10c9e5cc87e086171e0c26d8b32845b0c2c2bb822f1a0a2ccc11681ff0fee1f7c566872486431fa440087571a750c2e185822d06420fe41a68327067e0d2a1a6c22d08e62d5426d8b3306710d2e3de8b990fad0cfe30686670bd636d4741848302aa35ea190c321045a11cc2a78b5509b206dc19cc2b50fbd0c861168327080a0ce42cd8e8d1ad60c842cf87bc86731f943eb859f0fd10c9e3dd8b990fa90c2e2398db306150c8623987cf0d420c2e1a2820306162eaa097c1691c9e127c097430b8242124a173c15505cd0bb62b482ec85f7005c11942f38a32074a176c6cd0a3202a42ad40c78a32127422180c685cf120c74942e587f21b62163caf70472119a15fc15515ed0ad674687c48547363c50e8e8d0e8d04ee1fe813a85230ff470640b784562caa02cc0b700b107061f985a08277070409d428f9b620c2a144c16907a50a0e32a84831c7d09be1cd8dce84db0a44519425f8376267410f425d874a0772127cd890669022e0458e94849b09f42a6422982aa2d1a0fec2490b6507ee09086bc83e715ac12482811a3a12a435141ed86121d8c72b805d0125079e3ad816782ce10da0dcc11f092506de1848a471cae0cb436541b585e60eea0d9c5731d0d06961d283a90efd05ee28c825d11a105be35c825b1581031e1fc869c818302a423440058512001464340a98946128403040858ad6093471b407f96b6145c1a985b90abe067425686db06623a3a020c34b108100c62b48e3901e60f5a007c56b00b601741278710800307b4018844103e607ec00780a9000207ec00784f9018e06d41a98b930062145429c80c10c9a145403f8656801f0104000800f10ce00c422189a6801f010452680c7036a08a40b78b6b006213e429c80010a2a003c1ae84f307f22364042416f969e031e018844103da010400080c702de07e44338ac30ad202a408a866a82df06e400080c70ad207e40188657093a118402085331392097a063c0310882031a0a4cdb10101031e0208867006207b4000851503f607e43a781f2806307f401840a7856638ba018c1ed02f608a429c84f900022ab400080310a2e079c0bd81b5045214e427c814903f612045a780a7036e003c063840317260d4c1d640a796b605a4053414983f601040f38031000205ec11484f904da06d411484f9169e06dc00781a5036500c6000817b0452010427c80310902182443340318082219c0fd80010ad207e4020826f02f606d4114828307ce2dac0d98bc9118226341e0803500620d041908e3905f20c0408d8ad5095a05bc2b08149046a21e413985fd0c8221fc6ed888285072d3c0bd426f808213e40bd8229000209b6041886683cf05ec1148001164a079a12fc9e114c226844b088cf1d8629720bdc17b03da000210dc09d064508461db845283e7010442d41e78082219a0d2c35308062e4a0bdc1f9008207b40d2817b10ce195c561849b04be04445d541a58082219c0bd81ed008207e40d2804710b505ee0fc81fb03da010443381e702f62e7a0f3c56910b6079c023812b068238e438a8ad5095a1d2a0f3c56906ea13142718ed315d1075e15e84ac83a70edc21741b9808229320d2c569034906ce5b58084834b170c561805d0cd501060fd84f9008207e40f6801108ea000411886091b5a065c02581a5188e1bb20d2c3690021067e56d8c2e82e70cc404940cd819a3b120a2c34108a504e628084ff108d04766c98cbf0635046614f83371a59045e2448c8881ab12e4069c33702f103362768e2c816b2d6c42840899c4204146794041816a07e40f6801100020224020813910a102d60fc81ed0022000404480a188de159c2488648811307b40fc8011008200040fd808909f215a400885230106075c02380a1072e24743b3839d069a035439240a18022011c40587f7103e1c9475f8b73046e06cc0aa8da1019a034c55c87c4808f0ddc599821b008d02260fc81ed0022010440688210ff2219411b8088808313e400082290082020e2398608808308a400084f9008206d41148083046a087c5a781fb131a3b5c428408381062194044c7f90a0631e43e3408383f22082000c001088e07e404180a10161020e041800103fa046404480b510b5022608c808903fa221a044c1fd0232200c04481fd014204640008083023a205c43f81170fa104760fe88170dfe142469384831722216a08cc001010615cc0fc80110a6a302c00080890142))) (q (q (ReplayFast.packedGroup 6 0x8bc73c85190b4d000e23f84e90a6a14cc26f84e709d614fc21c844702a60b3c0858003062a065a172c577044e2cba167c4f7082a14f427942cd9bde003c04842af8a1a14144be424987120abc12442cb8ad2136c26a83c71ae6157c08a819d01a5067e00087e682ff05fc0cf42af85c60b6c66b417d88e61b2a0b4cb190e8104be1f9868f09ee08ac05c8169161a1d8c1b186c50d6619dc59b834d02fa04bc52f80f8855b07441d142a983ea097a151ce2518a10a0e293860d09fe289a0f6c47303da06da05ac3450ae611e405a84c682df15dc59740df897205bc22c40db871e389a067cc2b01be0a0c06780db16f90a0e06f86df16c509663ce875104761da2124cbd105ae2f4a11fcbbf196a0b5465940dd992a326416a8ba681af0b2c73a8a6881a331d406b80dd01a22e0a11bcec7185508b619684b0843f0f041ed421b8eae298c2448ecc83af075c57041e787e61a3c0f34209859a39d46c4831e81ab035471c41fd884231240fe857d1aa507f652a823e818f031c24e85430c4107ee24181f387e6291a0e7c22b17f506f600989c682ff0bfc56d817f187106560de840083230c04049417988e60c0c19d86ca82df0cdc17c85c082b3056460d41678d36306a0acc1590c6903062408619061234b40c4829b0181056630f8370825324641048324824f0c2430c816d001a2b2207ec4fd13a903e629a82e481ab1b3428c816e814f012c1578b848033121c06a40098012006405340d39c5a3aac03040b180861912054c3070551028618484730aa502562438d1b059e034c33e408989be1bf202bc0f50e7900fe2ba82f6801f0004007801100ae025405080a90112140c2938e8d0cce19b46838595007e1f3c19c8473061202c414c829f18361f2a044c095001e0044050808901f2202c2818237162e01c42c940f9801e207a044c5030a4e199c2f580471042022440640b19a5a0cdc12384b8815302a40508503001e015c293866d0b2a025400887d90fbe1fa4239830901720a643dc87e519ea046401640a98142140c00780110fb21f5c29386670bd602243ef403f88e608ac0b4819500960ed401f86b30d8a04a412c80a9060611a2050c0950fee003c00880470ff10256007801100ae025405080b1001e00440578e8d0a06149c338860302ce1efa058c5030a4e19c4301866519fa1f643f687e91ae22d4c26081a109061f9472787b88143003c04a87d51d1a004405787ba812b015c04a80a1024e003c28185270ce2180c33285e10cce17ac70b81770022115405880fd02b2022407c415982b2206207ec5030a4e199467e882d100e03f47584127824e183440241278ce2180c093800f01620872093c00f0fe1028600785570a4e199c33885eb0c06028409387d7046e0872093c011121623dc1978901067e03dc54e40a1801e004447388f511ca08e41318483172223b204ac00f00ae004404a85270cca19c467e860301423a343ba87bb024e059e0ac87d2824f22d445088ad01fb0fe419f40a180ae003c04a85270ce2180c3338011014203f4480800f01621fa463c87b881fb17ac3ec808911f6222c4c188fc8143239c47a88f311ca31c44444057801e004402b81270142214207cc80b19e638847208b0500f603e202bc0fd10a2003c07e801106121e2462985270cca33f433385eb00ae02e40b3801113ca1fe4044881882cf003c00881670ff2091c5a94167801e208207ec00f0022059c62980fc82cf0d142b98473091e131a07ec00f002215cc1a2805701c6149c3328cfd001e0044239881f0fee18e442e40e39b660d142b9847306120c2c6968323006606242638d470bea03f4249405780ae003c00880e310a2049e2488a4709c2117c4a740e380ae21a402b83270f8d025627e8503045a155a046c473061234b472e8edc80af003c0088339068a11cc184821b1a59003e000800f011a015c04a8481049215ac11381ff17160a0409381f2812b023404a80e302cd015e046805710d1059e3f0808d801e05e40b3800f02f207c415a808c82f3023404a8057032220120b3c5c508ed023602b808d001d02d62418178811b1fb40f887de801f02540468191001e1fe2046c7e1001f02d400785c5045e120404a8057011a140c0b385270cda22f471f4167903207fc53187330752353a046c7ef03fe1c6c1d4808c816b003c11785771a0a171424081fd1b561f7c75586c8801f025400780b501c7073c0d58ce70f8d02d63f0800f9b9602541f28405016a003c74682a3156a1eea007c0b50aee372c04a83e508aa10140b380e30a561f7c33386410d1a003c04982f9060211643608dc882cf372c05a834503f60d5a05ac05705061fb204ac095016a059c101c7ff0a06080c5fa4167845e059c2b5821f055a059c428856b05ef08bc18542ad82ce011c40587f70a0607fc144c0f50e49059e117848100ae21746d882f7031e012c0b340b5816a1f9a10fc249051102d605a87e083fb015c3f640b580ae07f204ac057012a087c1568e8d0fa602d4746863b118902d602b82ad043e3a343e987cd1d1a0d7405a865e86bb11cc74687c516b60c2414c8955101a21846a7832186de00b2156c7e1043f015c10f8e8d0fa61f1402387cc85470e5c3c582a30c2622da10fc0570fce07f63f680470fbd038e1cb878b0546184c1564095843e02543f080e300ae) (ReplayFast.packedGroup 6 0x114422080090076210c1028112807721841f1801d0ff214340d5803b0bb617bc269834f06a200f437d87c6807b00743fc822f0456208440686e71c4234ec0a0813d0b0e05c201dc3e31066008c43288510c6618f42058409007604fc14f886301821f1a016c5450046219400e87f910a200143e3843908961124430883310ce1434293866d0b2a00f4410822717ce01fc16488430776280c15b827d193201ac5f44023807e0074007844d10cd00764288537003a008c2b68867005a1f1c027886903c2217c7468026809f214429b801d004615b4433802d0f8e00043f08b99007f111c42f402d90a214dc00e80230ada219c0278869005a02e401f844504cd013e01186bb0ace14645258a1b0dc100b6431801d004611e4016889b009d00b6016885f10a214dc00e80230ada219c27e830d053e1834333864107ca01a4430848b14562e3422d406987ca11e429b829102aa117422d82f909060c7c1e28343067a136c1a98182809f214401186bb0a6e00742b688670c1a199c32083591456218421f8022805b214401186bb03ce218c016843510c100b64288537003a008c2b6886703c221a430686670c82371c2ba83e90916098c22d823517fa1112011c1ef03ee219c432801d10a2208401681a100d21f1c42f848103ea36a42e6819702aa012c0118861168e218c0ca8436804712040fb886710ca007442884430ef214ac333866d1a0e190401188631d5a378471f845d10d20a7c24182f90b820a6c59180928047120442880b9004500b60fb886710ca00744288537000207d43f0806f10be00b474688610f8e14742218481032e02c441987790786012c18b8bcb165a013c1498cc080df07dc4338865089620cc3bc821880d331840fb886710ca007442881a10f8e079c21c85cd10c608a4430401d803a009e00087e0803b007443080270f8e005c421850b045620340d68545000a217c034845110ce0c841af4069804e1f1c2a2800510be08ac40681ad003a21841f180171086142c1348832805b214427f83b3097a00b408c8862804f009c0fb8866804f009c00e886109fe149c746866d10be165401e8059888e219201ec85100aa32240fd8862803b0074013c1ef1041007600e87c7045620342a2854b002e09ac21c844110be219c21f844310ca280c29586670cda341c32085950046218c1f28c5b1bc221a414f80df09061882011c85106122bec14c848310d21114131401d800211043f088671d1a10e442f40058892001400184f70b5217da002c47f000a005c00184f70a990016225801b07e6112400283c103fe07d400840058872112c00d83f30892111c001847f09ee001400e8d1f04ee054c00885270cca33f40118555046a07d43bb855100da3332011c00101b607d46e18a6318bd007621c801b08220fdc1f98447003a0044528817b04aa096c70781a70b9a12b4198832d15f9007627b8212800b006c27084830ab610e400d83f30896111c12e83f7000211fc002818d032e3764115801102ea07d456a8dc3043602f40388c40800b02c421c801b07e6112c223825d03ba0fd416484110002000c23f84f700961b4403b82dd062615341178189002208fc0fa8dc3003a086c09a8c3318ae3144625802f0009006e224844b088e10e4001847f09ee1a3c6bf82ab0162153400b822f0456006c01181c103120c6401380110d6a30ec0108059007a01a412e800103ea370c10d806e807b05ec28c806109e6096c047803c80d3054c13b85270cca33f4034838f1c3e1bac137406999e201d466640598a9a08bc008801702b9009e27b847f0006153422485a88047006c6bf843909ee11fc001854d045608bc0588449088e00040c6802700b2081c03480f3018a079c1ee830f078a138c01140c59afe13dc23f80030a9a000402c8449045e081c00d802700d203cc1cb844707ba0cdc18780c508c6120c42d852b0cda165425c8858818b08bc11b4069800213dc23f80031afe153411782070872063411580b105561a3c22383db023e03bc07486ab00c2058c0af8021018a041c7148068818b047c049830f07ad008e034819900460982034c0110abe054c4978731197a019c60a4059889613dc23f80030a9a005c224815d09ee11fc001854d002e1124225805900bf07d43bb405980b210ec608405980ce018c5e5402789ee11fc001854d088e009c2248d7f002e06d42258a03031a055421c80b1000207d46e18059032a031202cc22f03ea04b46e184491afe005c0da82ab0d1e13dc0108059019e1c9a013c44909ee11fc001854d0162009c0f38850804f08bc20c401b89ee11fc001854d045608bc00b80b10892112c22384390002017c034818d02aa009c0ba801b16da042c11bc0110b51042e085815d83ea0f02085c0010216280c0fa80c5818a0bfc0338c408217017402f86b907ad03163ab80911d9a2d1c46540278606009c231406980ba35fc21c844b09ee11fc001854d002e362405882ab0d1e112422380010382062418c810b02ba07d46e186b5187601a41ef83d70042016411b82a300de1d5c76680c510c631743c0406f98b201bc5ba42a38efa02441518b7482bb08ac117801100ba064442d410b9afe0c6418a84f708fe000c2a6844b0382017421c80171b1208ac2248447072e06d40c8833507ba046c117810b046a057442d410b82a6)) (q (ReplayFast.packedGroup 6 0x1df206dcd6f10690276224805d013a111c754812f08e20fcc21c81b71425027675483f3037614e427b809d105e147c64d8da515960ac4312409d83de3aa4223812f1076140421c85270cda19c42ca8603013a03563e08837010b068c604405d889220fc41e805d000a3af421c84470c1a19b42ca883b1062079c0ee8e5a80bb07bc21c844710760a0c33686710b2a180c02e8085013b271c0a188be810b20ec0428077137e3024049c07517fd021641d84830912077472882bf137d01764cb897f1146068460484391321016e5a38a2680b30f8c244867d0cfe1a04683862b0b2a306c29782d1097100e628684890476303a016c23d005900c609f81570c5e176c2e8818500ce060200dcc1b1a0e19442448e5f0e15001e00d805d0ad2001c07d81490021006e00d8569000e2d242538db116220f1c08a80da80370d4c00d8007124e1e1426d801b0002001c5a484a70ad22c4402e8db10a6e00c435c86e5022a0f244e785a90465006e2208007800e2eac00d80071c72024c0eb8db1057a2dc435c81150c95006e00d80071c72024c01c805b023d00e600d8db10d7a001c71c84c500720edc042805909c60f14229830f0622105202ccdb1000e38e402c86b8810b001c71c809309c20ddc0424039800e36c406a803880372b840c9801b0073001c71c84c505ea04aa00dc007098a0edc570801b1756114a00dc05d013a001c2628d7309c6138426a80011c7215a429b801b0071027600385690ac235cc27183c7022a38e46d882570d71024e194832d0d09021602c8047895a35ca003c007159e064c2b48b9d0d9a36c40b986e2800f01740238007022203940924007808e15a4560856109c6126424d8007078d011e023808501262dc40a2409396e2114c2b483d71582138c02e83c7021a0edc09240898002081a042c111008e01746d88569010a1bc42ac83d7024a074c1dc8452810b044402e812515c2011c0a2856904220f5a023c05d0ad214dc02383c9078a0434271855f0cc60854597404780ba15a40238d730ac2138c1e3808501121afc0184089800215a412b81071649006e00d8232810b01742b480470ac2044404283d115d102160238ae10ad20f5c225812a808f111c1988085008e12b2042c569000a016427084e5088e0ba4000805d164a11f41198ba10112021418784148113027420a40859b6203841588c3b04d901766d8856903e2368c08c805d025a048c09086c1010a1bcc049806116e22b042b082f90946066c00084e3078e2bac572800b159204d41eb868716620e5c13e82cd011205fc3e8800f11aa235c18d88d2826b017409681f10242024c6d886c11582135429b83d106223742096ce39098a01746d18db10d1a1c4c5b8834103fe04aa08fc047175612b202ec05d03e2064208cc2cb0425044e4b38a5c82171cac4a6871a820f0014119410587e607b207bc1ef001d03361158a2e809b091450b8010809317e402440338a0a142c521401f87ea105200ac0ef088e013400a8479061203346a3846901fe124a00ac479002a03cc191831f0066295c22782b3063a007c13640158a6e11e40838014809b01341848479020a03da083c4f91bfd041629b82170a9a13e400a40f78a6e0f1c00a84db1bfd013623c804d0a6e153410b83c881e70d1400e40ef8ae60072074c22b032e29bc025816500410216090808501b7129403040cf800223ca062c09115fd030618687e6817b213415b883c811f0ae41f5841e80ff095412f40778472098a037c66304b6157a02ccd73033a2b02027c4ff055d00fe1a0801c807b091c027402d82ae121c10784b30be213243418d1a804f06b411c850509160fa46ca84b30cfa17ac32e8ce30692082a011c3e50d22132c259401d803a008c432401d803a120c016886910a212242438861134a218a00ec01d007e217c0078867004e08044104027807e217c02c886307ca00b4434801d0ff22d4c33e867f004e17ac3e3806f046208ac00b87e1101a210c0d586311c2a03dc01e406f805a21a400e87f916a6009c3e38509007e217c02c886304761a44034c1550b99016600e803f10be003c433802d10d221443fc853708e6013c40680b90f8e1b5c4108b53004f19f42eb803f10be00743fc86fb004d013e284823d0aaa19f42f58e83020a172201fc01d0ff200b4434850910a214dc27b847d007e013c433858d0ae21f1c6f3880d047a01642aa867d0bd63a0c2e48c6702aa03dc6a3886280b321440168869090607cc431848700b1013e23e802d10d200743fc804f047a2034428806910c601bc3068667082a190427683f114562182037c851005a21a400e87f9009e08f440684f708fa00fc61a886500d2218c113823505560ac43628155168e3992034cba115960fcc3ad816b05620a3a027c059003a1fe401688690a1221440278d1b0aaa091c431404f805a1a2c434403f805a21a400e87f910a2208411d844910ce00440f9848304c500ee0d08580805b008c432801d0ff2214429b802d0076217c27b847d18c215342b585651042219c281801103ce07cc3e384830e1100ee00087e1003a003c43384f510a214dc01685650a9a12043e3813f0f06218c67c87f8805b00b401d403d90a20d24266834f06a22ce41e5886305f2116432186470bb217c401e403b803a217c00788670a22152c00087e110a2) (ReplayFast.packedGroup 6 0x1f0441c8481003202d441d40e3907a014c0718839088e18343368595069620ea071c83d008e20fa029c83d00a6038c44e81ef022620f402980e3113a0004009883b021220fc3ed881b1012022c57b807705ce20da084c83d00a620d400081088227014c41a883d000220c405c81098d3e1f02071c053106a20f40078053107a042400e87c101c620c2084c0c70cce000441a81d10fb5014e223801d07e610e4029883081fb10e4684407f8c8619fc6aa4047808e0072037c00100c31f1403f87de808f01840038853008e01bc06386670002001c040c7df03a21f12039c7c50fbe207c42982ad10b101be007800710a60186223800710b2011c2b4800701f603f424b8527103e26043e24047808e01cc6de82ec808f15a40028113023215a403984810012020407e80fb0d9a0184023810900dd011e2b4804703a6289208cc06100e61204004808104fd044e03984810012020403085230289002675a800882130184039856901fa1a9c12a81bb039e15740898e7880c336cc0398a4b01fa185c366806080e7003c003807310a503f600e8007023203ec07e8447021213ec1de85ff0ca621643e28143103d046600e80070a22216a087c0fb0021042600e807301fb0074003851110b600740038519018103ee07e80fb1b9600742b58533165e2bcc561827903d103f607d844b03fe00746e580fd0a460f0421740fd81f615ac2998b2f04fa007407e81ff023103f62b583dc81f7368c07d80c1801e214a049c23b0211022e2a78121181219b42ca809280bf110c02f845f0612044c1e4405f8116148c00a851d00be07d474a83c104be1514087801c80bf10e402f80c70cce19c4301823504aa048c02f8125185203f409581d101820a9447f412b93da1a644f441258fd23a344374123818e19c4301866d0b2a048c13880711be9048e45888b5186e22ba089c1f518c63a52045c51d087a090c04540c78a56044c090805f018e149c0898138824314ac3068113071e149c28084ff088628f2089c01d03ea044c2b486cd03de14ac1cb8ae88227149c27f860d0242044c53341218c1a0484295860d03ea0dca090c85d0a56183405d8b590349044e29384ff0a5618343d580bb10b9030e26c84f71d4501965ca89fe8083153c226885900ca030c091820500ae0a9442e856509ea000400e87250d6e34441d381c31d7201044058daf06e1030e00080c3111a068442e800100ae0a942098c1b08822452061c057054a030c08986350c6e187c2ef82050e7a0e9c04d858506e1044e02b82a51836110446440c380ae0a945d7885c80cb080440f405790ba015c0328013089e2162032c447089620ea02bc85d00ae01942258a0d00e715a4002406590ba015c03281230026007442980730ad22e74007407390ba125c42984810682003c52b85191016074c144406590ba048442d405790ba048408980731426112c09088cf13c2068402b812314a604fc06189610df6176c2eb85d10bfa061c032827481870954061848d0ad22932061c8cf09060ab2039c12300e620c4225807f9d1a214a039c8b900e6112c463407390ba044c02b800f11721b5429985190376095400e8569119a1b3424681eb03ea01fc2f380c30a92089422b81be80af0484091812b00ae112c4678a53134204fc0d6812480af048c095844b00ae3a344ec81a100e6293c28a86dd025a2912039c99b13b201cc0914057918e229400786d5003a125c1798056825b1d74293412b917226f44c781230242284c00981a100e610e45074073835a13fc1af84bd06d601cc545411390ba048c0908831089621740898a531b4604ac0ff878c82572b344ae41138226003c4b081ab119e04fc092cba9088621e2089c24b0906146423b82b5119e268409f81ad0c5e2ea42ed88790c7e3a2c089412380021f7a090c4510575047e2848610800708bc001816e81130224635824c823315a428b85110682087a029c00703d90146071801c808b11e43244043808601140288053155104566dc8c1a82230a9460e410d80021fa202fc05f07362102085c8310896214a02fc10b003a0e5c291877700be39bc008405f8a46017a085c39b003a001c2258845109e365c424410795f22f0a07dc0070039035e07d80d7040215bc27a8eb9021a07dc13040d781f6113427a856f1d7207dc1008107021a077c39085310882035c12483bf066e0a7c1878111078a0d2427681ed0b9618b4085872c8223077c3c78ee90f2504360038724820f13d42b78eb90902005c3048b5703ee08040ef890e81f71c84226874301f61cec10081f708821cdc39a873f020e1a243168cfd0982070c3a240fb8e4211343a182a50e7a001c3a28c1d01f5041e1528c1b01f7110439f40e596ae0072070c44d1075036e11e8c6e81ab18a420f408f8a16023a019c4ff0065027629c86d680bb14d41c0405b8fe620d402e8449013a036c02d8439045611f46d482b10556007441884470442054c1288253142e1ae41808aed049d016e358883d05620aac0dd84471076038421c80211876055406a805a81c320c40dd853906b631ec06a883e80b7016c51640db906a111c41a87f3013a036c1f88449107607740a980e1106a0fc40368bb117c62eec0a6802f0b7e181c1538285050e2fb46868bf081c320d41f881ef03ea12ec32986590cd2180c14189c51a5e)))) (q (q (ReplayFast.packedGroup 6 0xc29b80e10f7e1f4c3de87cd0f9e121c03b406180be0004119800f018e199c683840500c6378420487e707c214d404180c301920184184800d8eb607b40b6851d001a04dc22180c080c701bc02f80010466003c06386670c82101414f840701921f9c3ef8537000e038403140c980c202ce1be812680df017c000800f018e199c2eb8d070192102c20783e1099e0a7c0e587e7024e000a02fc01d008e017c202806e80bf017c00780c70cce190468381bb15da02cc17c83e1002a2d6c20580ff0fa61f3414b87ce81ff003c063866703a204340cf8099010300043f6405f81020424000800f0376000c02f80fe82130204000800f018e199c0e881bb080a1fa4030805f0fda022c3f24081801e031c3338891002a020207fc00f0fa61f2c04587ce81f712040444059818e016207cc0f1003903ce225805881e3001c0014035806a0712076c03501f103ae01a81b2810700d4041405d806a0172073c0350609039601a8d1481c700d41aa40e1806a256a06dc03516a9032e01a8b68818700d452440c1806a0a4a059c0350c39021e01a8086813b00d45904093806a0de2044c035081901ee01a8d0e80eb21bc4398c4f10d901ae07f8a1880b7026c2bd8a2080b3016402d806b00060fcc0238073887207b2035c011000201ac10187e680d7000402d80590872004c1d2806b021e314c292866d0b2a0044146800309720cdc01a8537003a15dc02c847d0002148c0ff808907b901ae3f4887d10022c9c43b40638fd21fb43dc87d702ae3a0202dc44700b3003c02c80450ff5016600981f900b207fc00783a501f6016c33385d71bde34ec3fd405b9a8a300202cc1f9001e1f8a02bc51d055101060d08a068007000c020885a80a708ec2eb82f080830814020872480930a94009400380821c940fa8003103e0304223804710ba1fdc42c823b1dd610e442a404180920104085404980021f7c01a8049001e010402b8b990f8a031c33685950cce007436e80f5101612041aa80af10b2006442b404990b6010422880128083010400087df10b61b741d585290cce186c024809b1a9a13441b882a50872214a024c8550082216c36e8001075614a433685950fbe026c1af84d10b2e0a7c1528853088e11f45658859023a215a020c003103e110442a844910a6010442e844d03ee21643fb8059098100b601a8eb8800707bc001820110b5000e01680c100060072016c035018203ec42e84fd0092000400e87c50fbe1fdc0d5847d077a2d542f6867f101600b474180db02aa120c72888568093080442d80c1088e2162022c1db001e208c02281db001e011c43940458a06149c0498670807f011400e4035806a03cc5948abb165201d45534035806a012455d8075007d012601a8b28807f00d45948aa6806b00741a0803f09ee150427a80130092114c20b8035154e2afc54d8053155e0b4c559832b08562b1454f8627003a019c2df8a8913c60c4c55b8bf315461aac1ed405381662a9a01ac04900b601ec03180531d3600d41b580e115bd018e009804900f601b4065405b8026018c072404980b60124036806b15e9016e20d804989ea012201fc4f5013a0bd401f804987a201cc07583c2807f106c04e82f5013a00fc20b804900e615242a0828109aa13740f5867300b601b458d8af516160544573407389ea0f441a383bb0656062a024c09d09ea038c1e0838707860f44009807305aa0122039c09d09ea038c1e0838707860f4426a80c300e601b458f4073890615242a0828109ee151c27c830f06322bb40cb807281c703b404ec03f0886027400980e3157e03965968b4d05aa2d1418c806715b9038e0098063154e2acc1698aaf01670c64071406380260b8416d8b430632018c56c409d807e0bbc21580b30139032e55382e1163d02ce00980b3154e0b8458f831900c62b42059c03f002613dc2a380b302520b0c1b580e11806032c17080e380ce2a22070c06705fd032e0338ad68167004c1898e9b01662c3c1708a9e8167151c26c846509aa15042ae841700da2abc5558ac5074a13d41b683a707322a3412080b301ce2a4204ecabf00f701b4596403f89ee13d401f845280b703c4546806d15bd014e27b82eb0419004e0898013106d006e11d81ab039a175c2fe8273047617f416f401380a6004c15d883e8027004c02d8053000207dc47440138026038c41a810907c6141441d80cb0cfa36141b2801a80b7014c226809d002608f40d5805b0a0a20ec24480cb023e19f433f85d70bd619042f286e70e822a640f2802b00f604cc73685910b620fa46ed858305163612009c05b0f8220240098053045614e4072409d82421fca03fc489052a01c451a405b8a9e01fc084883b0912038408c801300a6016c04e807f126204860fb805280b7038403f854f00a6016c75081ad03ee248a08cc2ad00b5038600087da80ff01fc07188350002014c382820111fd01fe029803901c1004e00087db0232014c0708481080a004c03f88bf024206f40e885fd0ca2050a03fc4810242152c09188ab027e11cc23c89c11076121c67380c90352132c0d6860500fe25fa091c53d00a6152c091856d1075048e24087c1055a121c239883882430804029411988fa20d2089c44100a50426226805281c71124029c0010fb620f4029801d01c620d4502800f1d1a031c33685950cce) (q (ReplayFast.packedGroup 6 0x7402580070902011407540078032000400e804b0016001402c800717ce00540178479068a03ac119844f014207fc006804700bd005600380190016001402c813f003e012c00a800d004e00f400881ef008200a200ac00b000a001c02c80190062009a003c0190016001402c801d0096001c00a802f006607bc014803b00b60ab201dc01900160014019805900960054017801d03de00a40d0813f003e2d6c2398309002e00ec009834102f900ee132811109062bec02640338096005401780190016001402c813f003e007401984730022036c01d8028806700340058005003233e4008401980020062005c447005e10e4005401f803a012c003801e80170074025800708fa12d4026800b0896010c082800d02a60fa4028804f041200cc20f862b0ca612ec0368bec809f0fa40038aed01760be402788f11bb5014602683e90026012c00e805115da0ec417c8ab105ae0b645fc405180a20132021c48303e6010a005c44b096a007402580070002028c023800b082207b402181531886019c02a831515da0f043bb8c5e8017004c23e8acb0086054c6268b7900160b547158c54806b00d4199405f827e33b430a405d890203a2002c00510e1016e00281d880b300143e84055800a0312028c0050179013600288788097001442d4047800a0242022c0050b51010e0028730805f00144414029800a20aa013c005102d007e0028886803300143f54017800a2132008c00510050036002887e801711f4155801e800b0044014844b002600141d580590cce186c2eb81770032002c04d805b039a06bc26881b106e200bc1508036800b0044014844b00b2199467e866d0b2a199c32080051d7a14ec009844701e610e423f80170032011c006872503ce0e94399872b0e5a010c01380cd0e3900a600b800b0e5200a400e80110032011c00584fd01360ea407a8d450cce19b430d86410b2a309426784d1101e0dc405780e3053e21b403a886f18fe12dc06f4017802e0112021c047105a209c61b88288053011c0058872802f07d40794011803a000c02380110052010a008c04301e607bc021844b002610e4008860d0cda18f43338641088e000c02580170f961f341608a2b06a61f0a025c60d0cda18f4333864110ee21f41608a2b06a6212a00bc017010a209200bc60d0cda165408b81a1192e21d2008c043088e011c00b804b0022031c0f7866d0b2a10e444087d310f6221402a882c802314e417280108097011c021800300530fcc2238072802f010c07980470086111c44281ef002e011c4164017808e005c02588a8802f031c33886030cda165433385d7008e010c00c81ad0e8210e400b83670286237401488e0802f010c06386670bae00643a0809b008e005c0fa874480970b140634043808601160fa800b0ff607fc02240438016010c1d487288087006400580011bde011c349885310e61ca427e8d450f921fec58080f5184a19b440784cf09a2165400a859710de0a7c04c886d03de34b430088228033000400587e3008e000421c844700320fcc0f687de8033000400c84470fd200142a2843908fe1f9c0c78155168e1f9200cc00100861f9c07980c70cca33f433685950c7a199c32081db003213f43dc84470fd2121c68d8c8903fa000421c81ef120d010e023800107e61f7c00e81f30eb6111c0bc80fc8033011c040401787e6031c33680030b2a24dc644400f96b6000a006c0890039002e006800b001e06ec1158eb7002e120400c816502c2065c025800306b23aac069804d00d500662408b968017002c00780c70cce341c00c8de30025002e005800f018e199c00b81c70bae010c3a081f51195010e4098017801e07d400c8405002e02340014017801a014424080470086007400c800f0a46065402f81630d72005c03083090005005e29a8481002e02fc0cb80931caa344c02580e700b90186291800d001e0064028801d00be05542408047066e031c3368595080a1ddc1e08061032e114c4c28483097202da030c0510a6a00342408189063201ec00c8013080a148c22989850856041c03880dc80bf06341898dd71579014600684810162014400e8b3503722eaa028c0f70016071c00680af0a6a0064291801d068a15cc07082fb07820f5a00cc01903ea003a00cc051089e00741a0800d014e003c06386670bae002c0e684cf0e8200342408405003a00246838409053e170400c804710ba0c2402f88188033003400e8481001e031c3338d070bae002c0e684cf08120a7c2e08741080a002400c80af0006017e2408e0504420c040264019801e031c33685950cce0034240880b0612204c00c881480a300342408405089e007400480a7008e002c0e3800f018e199467e866d0b2a199c3ab8a630116006427e8ecd119614d402880ed01f60d243af83fb03920654057858f06b20b1c4054051868202a2005c0470002003c063866700161f9c006866d0b2a120402887e900321fb2028c00100161f9c00780c70cce02d400e400b801a002c02880028017000435280010fd2003c006819500be002c21b87de80bf031c02f866d0b2a1204010804b0fbe0c24599832309da0cdc71a8a4680bf2f9c3ef400d81ee007402f80010466003c06386671a0e101402380030a6e0384030830901660a7c20483e10019018602f800104660184037813f008e) (ReplayFast.packedGroup 5 0x142004c0310012122401388008013000400480150912009c0284009802a122c00087e7001e0054000803d0e3200bc11d8489004e244c00e80ad0012001c28785ff04e6046c0218016802b14140d5803f07c6010c03080150476008c59e80ab00ba08742fe865d06920dec1c88018802b010c035803f07c606ac0ed848b091214142a7848300e63a7c32e85d50bc6009c0258041002a079403880ab015e34ec02d809701a101ce01f81ab00dd01c601e802700ad01be1b38365022a073200ac235009601044a5801480d71c1401fc01f0906122443780ef007d017625580711c0d006602e823b0356122400c82710bfa175c0e68027007a026c3c3401980ba1414244823b0e0a00640a583e30356122c03882730bfa175c2f5865d039a01f40138a3f118602bc2c88998804717942ff821c803306ac11d85050046078c2f285ff05bd005e03183da8017005c00c800b00262f4200bcbd319ae005c66d403b807623bc026401997aa006466c406580c60072019c06500660292032cb5103aa032a00ac01500c9001606b800480d3005412c4067802a1622031c56f00090186296800480bf0054412405d802a207202dc01504c1016600a876a80af00543b84055802a241a028c0151211013e00a8904809b0054485404b802a27da023c0150e99011600a8938808714c40024041802a22c201ec205000900ee00a88f91b8100ce20880868007001400a83af0a2615bc0018b6e806307dc002402f88a2001200fc449000900561008004801b00bc0068bd1002a3362006c00d003e2f52017ccd3179e005c667402988820012013c44d0009008e0d58509122d0086287867e80270b5c009401f85aa004a00cc2d90025005e16d8012802b0b840094011874e004a006c2d30025002e171801280130e840094007856e004a001c3530005001600e804b003e14dc00380fb002a00bc0148005001a02e40138239001201fc026400980960014006801f000e007405c8027007a004429b80fb005208e400c8001147205540b481f5008d00160058023004e001c018813b0902027400f8015005e121c00e804b0a6e03ec0148009000a008433e8c8d0076004428381bb0066005a010c4811a0e19046f18cff002605541a08925014e1acc0108101044500ee01880070902002c0118027013a08ac00f8015005e121c00e804b0a6e03ec01480090aaa323411a80110376015c019cba101ca0172018c0070016008c013822b000a007c00a802f090e0074025853701f600a4240804d0a0a16ec04a86810476004414e80cc8047001c022801f002a00bc2438005003a012c29b80fb005208e40348022802b))) (q (q (ReplayFast.packedGroup 4 0x7c01880030ff60074032804300a617ea005c007005e007c001800b01f221ca005c0490016003604d815909a201ba005c0f9007a1cca003c027005e00c401e80030022001c005800d0092306c31b85df01f209ec3ac400d803e00f43ca80f10f49002e0178011003e00c401e854f0a0a0024005805900ce1d4c6078295002a1252005c0090a0a01241f18c1b0e1618b400980d4800f00c401e800300ae1d543cc80f10f6a1d5c00d4003805e000c01e80110e31000e00c854f0086005c0018031004e00a401d805b1976001c005888f0342247a005c0030032153c018803b0086016c5ea88df007a1c64014801700c200bc0048d9519be1a0c01a8603001a09cc01980d8800f000c00c854f006200ec021805b194e327c0988bd511be00a40138061005e05dc01285b505fa16f40a7800919be054c01a84550016056c1168163195d000e001803d0e31000e013801d005200c400c854f005e0084067800f0006001a010c0290062005c00c8065005a1ee43f280390fa9006600e80f10fd9005e00f804f003a018c078804d002e009c0288043005201545d2870a802f007c027802f0091005611d8009013e19ec098867d0cfe175c2f2862b1a762cf40158079028e00dc2da808f0205001e490891f1226002400380ad00423652007c0cf0476) (ReplayFast.packedGroup 2 0x7c018803d0006002c004800d001e011c3a982ad000a0072007c00d001600242a7802f003e00c401e8003001e016403384950072005414a400f8a9e00c401e80490e0a059c0028068801b001c0178003001e0124006400f801600240328043003e00c4001801d001e01142fd85db0b2a2e9425c400f8016)) (q (ReplayFast.packedGroup 1 0xa4018803d000a3b34078800310f6006c3fe4007800a00a402f4005807a000c0218007000a026c0518c4100da2dd2002c005004e00f43974005805e) (ReplayFast.packedGroup 0 0x8007003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24800 : (runProg 6 (evenMask 217) (s24800,get4 s24800 0) p24800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s24800 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4963 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5652,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2551 121),(R Z6903 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩,⟨⟨(R u1 Z402 1),(R (R Z5053 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1656 u88 88),Z5868,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7286,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3884⟩,⟨⟨Z644,(R Z5344 u45 45),Z644,Z644⟩,⟨(R u102 Z1899 102),(R Z6356 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3021 57),Z4602⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5513 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2217,(R (R Z6753 u68 68) u88 88),Z2217,Z2217⟩,Z3320,(R Z4869 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4984 u14 14) u48 48) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R Z2635 u52 52),Z7049,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3715⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5222,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u42 Z1714 42),(R (R Z5980 u68 68) u83 83),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2865,(R Z7538 u82 82),Z2865,Z2865⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨Z794,Z5416,Z794,Z794⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6504 u88 88),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3069,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1197,(R Z5564 u45 45),Z1197,Z1197⟩,⟨Z2251,(R Z6786 u68 68),Z2251,Z2251⟩,Z3422,Z4890⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5021 u14 14) u45 45) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5813,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7124 u88 88),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3803⟩,⟨⟨Z540,(R Z5278 u48 48),Z540,Z540⟩,⟨Z1799,(R Z6016 u68 68),Z1799,Z1799⟩,⟨(R u116 Z2910 116),(R Z7708 u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4106 u14 14) u78 78)⟩,⟨⟨Z884,Z5441,Z884,Z884⟩,⟨(R u102 Z2067 102),Z6600,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 Z3200 126),Z4780⟩,⟨⟨(R u121 Z1279 121),Z5594,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2292 u106 106),(R (R Z6830 u68 68) u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3501,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z5037 u14 14) u48 48) u78 78),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1601,(R Z5835 u45 45),Z1601,Z1601⟩,⟨Z2758,Z7194,Z2758,Z2758⟩,Z3839⟩,⟨⟨(R Z569 u28 28),Z5309,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1833,(R Z6128 u88 88),Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7798,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4350⟩,⟨⟨Z1051,(R Z5486 u45 45),Z1051,Z1051⟩,⟨(R u42 Z2138 42),(R Z6731 u68 68),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3261 u111 111),Z4823⟩,⟨⟨Z1361,(R Z5630 u45 45),Z1361,Z1361⟩,⟨Z2507,(R (R Z6860 u68 68) u111 111),Z2507,Z2507⟩,Z3572,(R (R (R Z4945 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4967 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1447,Z5678,Z1447,Z1447⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6935 u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3644⟩,⟨⟨(R u65 Z422 65),Z5193,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z5954 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,(R Z7436 u88 88),Z2830,Z2830⟩,Z3984⟩,⟨⟨(R Z650 u78 78),Z5349,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u102 Z1905 102),(R Z6404 u83 83),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3031 57),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨Z1110,Z5519,Z1110,Z1110⟩,⟨Z2225,(R Z6758 u68 68),Z2225,Z2225⟩,Z3324,Z4874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4988 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1533 126),Z5702,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u116 Z2644 116),Z7075,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3757⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5234,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u102 Z1739 102),(R (R Z5988 u68 68) u88 88),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2872,(R Z7604 u83 83),Z2872,Z2872⟩,(R (R Z4066 u14 14) u78 78)⟩,⟨⟨(R (R Z808 u72 72) u78 78),Z5426,(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨(R u71 Z2007 71),(R Z6514 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z1235,Z5573,Z1235,Z1235⟩,⟨(R u42 Z2258 42),(R (R Z6790 u68 68) u111 111),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3428,Z4895⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R (R Z5025 u14 14) u78 78),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1583,(R (R Z5819 u45 45) u48 48),Z1583,Z1583⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7147,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3821⟩,⟨⟨Z545,(R Z5287 u45 45),Z545,Z545⟩,⟨Z1815,Z6044,Z1815,Z1815⟩,⟨(R u57 Z2939 57),(R Z7723 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R Z890 u20 20),Z5451,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,(R u126 Z3206 126),Z4794⟩,⟨⟨Z1296,(R Z5617 u45 45),Z1296,Z1296⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6834 u68 68) u88 88),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3519,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R (R Z5041 u14 14) u48 48) u78 78),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1605,(R Z5852 u48 48),Z1605,Z1605⟩,⟨Z2769,(R Z7211 u82 82),Z2769,Z2769⟩,Z3860⟩,⟨⟨(R u92 Z578 92),Z5315,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1844 u52 52),(R Z6192 u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2959 121),Z7823,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4478⟩,⟨⟨Z1058,Z5494,Z1058,Z1058⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6736 u68 68),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3293 126),(R Z4831 u48 48)⟩,⟨⟨(R u92 Z1377 92),Z5639,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u57 Z2518 57),(R Z6865 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589,(R (R Z4949 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4974 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5683 u45 45),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),(R Z6988 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3658⟩,⟨⟨(R u65 Z430 65),Z5204,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5962 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2853,Z7457,Z2853,Z2853⟩,(R Z4018 u45 45)⟩,⟨⟨(R u71 Z739 71),Z5384,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1953 102),(R Z6428 u83 83),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z3045 121),Z4690⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z5527,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2238 u111 111),(R Z6763 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3331,(R Z4881 u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1544 126),Z5706,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2656,(R (R Z7084 u82 82) u88 88),Z2656,Z2656⟩,Z3778⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5244,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u102 Z1757 102),(R Z6000 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2876,Z7659,Z2876,Z2876⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5431,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R (R Z6524 u88 88) u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 (R u92 Z3117 92) 116),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u57 Z1245 57),Z5580,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2275,(R (R Z6805 u68 68) u82 82),Z2275,Z2275⟩,Z3445,Z4900⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1590,(R Z5824 u45 45),Z1590,Z1590⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7154,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3827⟩,⟨⟨Z550,(R Z5291 u45 45),Z550,Z550⟩,⟨Z1819,(R Z6058 u88 88),Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z7771,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4206⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5474 u48 48),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2099 57),(R Z6714 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3231,(R Z4806 u48 48)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5622,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2498,(R Z6849 u68 68),Z2498,Z2498⟩,Z3531,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5045 u14 14) u78 78),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5858,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2803 126),(R Z7243 u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3864⟩,⟨⟨(R u92 Z588 92),Z5322,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u116 Z1852 116),(R Z6300 u83 83),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2963 121),Z7845,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4498⟩,⟨⟨Z1073,Z5498,Z1073,Z1073⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6741 u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3303 126),Z4835⟩,⟨⟨(R u92 Z1426 92),Z5644,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u121 Z2535 121),(R Z6873 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596,(R (R Z4953 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4978 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1485,(R Z5691 u48 48),Z1485,Z1485⟩,⟨Z2626,Z7038,Z2626,Z2626⟩,Z3670⟩,⟨⟨(R u42 Z450 42),Z5213,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u65 Z1700 65),(R Z5972 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2859,Z7470,Z2859,Z2859⟩,Z4034⟩,⟨⟨(R Z754 u111 111),(R Z5396 u45 45),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u102 Z1963 102),Z6492,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3057 121),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨(R u71 Z1169 71),Z5556,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u42 Z2244 42),(R (R Z6780 u68 68) u83 83),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3339,(R Z4886 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4998 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1557,(R Z5800 u48 48),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7107 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3784⟩,⟨⟨Z523,(R Z5250 u45 45),Z523,Z523⟩,⟨Z1779,(R Z6008 u68 68),Z1779,Z1779⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7698 u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩,⟨⟨(R u65 Z856 65),Z5437,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u8 Z2049 8),Z6580,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u126 (R u121 Z3157 121) 126),Z4772⟩,⟨⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,(R (R (R Z6815 u68 68) u83 83) u111 111),Z2287,Z2287⟩,Z3491,(R (R Z4921 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1595,(R Z5831 u45 45),Z1595,Z1595⟩,⟨(R (R Z2740 u54 54) u61 61),Z7163,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3832⟩,⟨⟨Z557,Z5302,Z557,Z557⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z7778,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4322⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5480,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2126 121),(R Z6724 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3255,Z4812⟩,⟨⟨(R Z1339 u82 82),(R Z5626 u45 45),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6855 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3566,(R (R Z4939 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5049 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1635,Z5862,Z1635,Z1635⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7268,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3880⟩,⟨⟨(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R Z5333 u48 48),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,(R u126 (R u121 Z2998 121) 126),Z4510⟩,⟨⟨Z1077,Z5506,Z1077,Z1077⟩,⟨Z2198,(R Z6747 u68 68),Z2198,Z2198⟩,Z3315,(R Z4842 u48 48)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),Z5648,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2544 121),(R Z6880 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613,(R (R (R Z4959 u14 14) u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4964 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 Z1439 92),(R Z5673 u48 48),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2556,Z6905,Z2556,Z2556⟩,Z3619⟩,⟨⟨(R u65 Z415 65),(R (R Z5054 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z5869,Z1659,Z1659⟩,⟨Z2825,Z7289,Z2825,Z2825⟩,Z3886⟩,⟨⟨(R Z646 u78 78),(R Z5345 u48 48),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u102 Z1900 102),(R Z6376 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3022 57),Z4610⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5515,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2219,(R Z6755 u68 68),Z2219,Z2219⟩,Z3321,Z4870⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4985 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1498,Z5699,Z1498,Z1498⟩,⟨(R Z2637 u52 52),Z7064,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3716⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5223,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u42 Z1720 42),(R Z5982 u68 68),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2866,(R (R Z7561 u82 82) u111 111),Z2866,Z2866⟩,(R (R Z4058 u14 14) u78 78)⟩,⟨⟨Z803,Z5419,Z803,Z803⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6506 u88 88),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3071,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u8 Z1198 8),(R Z5565 u45 45),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2252,(R Z6787 u68 68),Z2252,Z2252⟩,Z3424,Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5022 u14 14) u48 48) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1580,Z5816,Z1580,Z1580⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7127 u88 88),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3805⟩,⟨⟨Z541,Z5282,Z541,Z541⟩,⟨Z1805,(R (R Z6020 u68 68) u111 111),Z1805,Z1805⟩,⟨(R u116 Z2916 116),(R Z7713 u88 88),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4108 u14 14) u78 78)⟩,⟨⟨(R Z885 u20 20),Z5442,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z2068 102),Z6602,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3201 126),Z4781⟩,⟨⟨(R u121 Z1280 121),Z5595,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u106 106),(R (R Z6831 u68 68) u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3503,(R (R Z4928 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R (R Z5038 u14 14) u48 48) u78 78),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1602,(R Z5836 u45 45),Z1602,Z1602⟩,⟨Z2761,Z7198,Z2761,Z2761⟩,Z3854⟩,⟨⟨(R Z570 u28 28),Z5312,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1836,Z6138,Z1836,Z1836⟩,⟨(R u121 Z2956 121),Z7799,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4374⟩,⟨⟨Z1053,(R Z5487 u45 45),Z1053,Z1053⟩,⟨(R u42 Z2140 42),(R Z6733 u68 68),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R Z3263 u111 111),Z4825⟩,⟨⟨(R Z1363 u28 28),(R Z5631 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6862 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574,(R (R Z4946 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4971 u14 14) u45 45) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1461,Z5679,Z1461,Z1461⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6940,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u65 Z424 65),Z5194,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1677 1),(R Z5956 u68 68),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2836,(R Z7437 u88 88),Z2836,Z2836⟩,Z3998⟩,⟨⟨Z651,Z5351,Z651,Z651⟩,⟨Z1914,(R (R Z6406 u83 83) u88 88),Z1914,Z1914⟩,(R u57 Z3032 57),(R Z4666 u48 48)⟩,⟨⟨Z1112,Z5520,Z1112,Z1112⟩,⟨Z2230,(R Z6759 u68 68),Z2230,Z2230⟩,Z3325,Z4875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4989 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1535 126),Z5703,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2645 116),Z7078,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3763⟩,⟨⟨Z493,Z5235,Z493,Z493⟩,⟨(R u102 Z1744 102),(R Z5994 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2873,(R Z7608 u83 83),Z2873,Z2873⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨(R Z809 u72 72),Z5427,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u71 Z2010 71),(R Z6516 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u57 Z1239 57),Z5576,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R (R Z6794 u68 68) u82 82),Z2262,Z2262⟩,Z3430,Z4897⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5026 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1586,(R (R Z5820 u45 45) u48 48),Z1586,Z1586⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7148,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3823⟩,⟨⟨Z546,(R Z5288 u45 45),Z546,Z546⟩,⟨Z1816,(R Z6048 u82 82),Z1816,Z1816⟩,⟨(R u57 Z2941 57),(R (R Z7727 u88 88) u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z932,Z5452,Z932,Z932⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6636,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 Z3208 126),Z4799⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u111 111),(R (R Z6835 u68 68) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3521,(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5042 u14 14) u78 78),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨Z2770,(R Z7227 u88 88),Z2770,Z2770⟩,Z3861⟩,⟨⟨Z579,Z5318,Z579,Z579⟩,⟨Z1845,Z6236,Z1845,Z1845⟩,⟨(R u121 Z2960 121),Z7826,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4486 u48 48)⟩,⟨⟨Z1067,Z5495,Z1067,Z1067⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6737 u68 68) u88 88),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u126 Z3294 126),Z4832⟩,⟨⟨(R Z1393 u83 83),Z5641,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u57 Z2521 57),(R (R Z6866 u68 68) u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3591,(R (R Z4950 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4975 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5685 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2598 116),Z7005,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3663⟩,⟨⟨(R u65 Z431 65),Z5208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z5964 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2854,Z7461,Z2854,Z2854⟩,(R Z4022 u48 48)⟩,⟨⟨(R u71 Z742 71),Z5387,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1954 102),(R Z6432 u83 83),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z3047 121),Z4698⟩,⟨⟨(R Z1126 u88 88),Z5528,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2240 u111 111),(R Z6772 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3333,(R Z4882 u45 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1547 u78 78),Z5707,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2665 u83 83),(R Z7091 u82 82),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3780⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5245,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1762 u106 106),(R Z6002 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2877,Z7663,Z2877,Z2877⟩,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),(R Z6532 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u57 Z1248 57),Z5582,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2277,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2277,Z2277⟩,Z3446,Z4901⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5030 u14 14) u45 45) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1591,(R Z5826 u45 45),Z1591,Z1591⟩,⟨(R u116 Z2713 116),(R Z7155 u111 111),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3828⟩,⟨⟨Z551,Z5298,Z551,Z551⟩,⟨Z1820,(R Z6060 u88 88),Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7772,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4218⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5475,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u121 Z2121 121),(R Z6716 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3232 u61 61) u64 64),Z4807⟩,⟨⟨(R u92 Z1315 92),Z5623,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2499,(R Z6851 u68 68),Z2499,Z2499⟩,Z3545,(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5046 u14 14) u78 78),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5859,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7244 u88 88),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3866⟩,⟨⟨(R u92 Z591 92),Z5324,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u116 Z1858 116),Z6304,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2964 121),Z4502⟩,⟨⟨Z1074,Z5501,Z1074,Z1074⟩,⟨Z2189,(R Z6743 u68 68),Z2189,Z2189⟩,(R u126 Z3304 126),Z4836⟩,⟨⟨(R u92 Z1427 92),Z5645,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u121 Z2538 121),(R Z6874 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3608,(R (R Z4954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4979 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1487,(R Z5692 u48 48),Z1487,Z1487⟩,⟨Z2631,(R Z7040 u83 83),Z2631,Z2631⟩,Z3708⟩,⟨⟨(R u42 Z456 42),Z5216,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u65 Z1701 65),(R (R Z5974 u68 68) u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2860,Z7479,Z2860,Z2860⟩,Z4038⟩,⟨⟨Z758,(R Z5401 u48 48),Z758,Z758⟩,⟨(R u102 Z1966 102),(R Z6498 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z3058 121),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u71 Z1171 71),(R Z5560 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u42 Z2245 42),(R (R Z6782 u68 68) u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3341,(R Z4887 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4999 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1560,Z5807,Z1560,Z1560⟩,⟨(R u116 Z2697 116),(R Z7120 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3787⟩,⟨⟨Z529,Z5254,Z529,Z529⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6010 u68 68),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7701 u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z4096 u14 14) u48 48) u78 78)⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5438,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u102 Z2058 102),Z6584,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 Z3195 126),Z4775⟩,⟨⟨(R u121 Z1274 121),Z5589,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2289 u106 106),(R (R Z6817 u68 68) u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3495,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1597,(R Z5832 u45 45),Z1597,Z1597⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7164 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3833⟩,⟨⟨Z559,Z5305,Z559,Z559⟩,⟨Z1827,Z6076,Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z7787,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4334⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5481 u45 45) u48 48),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),(R Z6725 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3258 u111 111),Z4813⟩,⟨⟨Z1341,(R Z5627 u45 45),Z1341,Z1341⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6856 u68 68),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3568,(R (R Z4940 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5050 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1638 92),Z5863,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2813 126),Z7273,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u45 45),Z5337,(R (R (R Z625 u5 5) u15 15) u45 45),(R (R (R Z625 u5 5) u15 15) u45 45)⟩,⟨(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R Z6340 u111 111),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45)⟩,Z3018,(R Z4590 u45 45)⟩,⟨⟨Z1079,Z5507,Z1079,Z1079⟩,⟨Z2202,(R Z6748 u68 68),Z2202,Z2202⟩,Z3317,Z4845⟩,⟨⟨(R u92 (R u84 Z1434 84) 92),Z5649,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614,(R (R Z4960 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4965 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5676,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2560,(R Z6906 u88 88),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R (R Z5055 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),Z5871,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,(R Z7349 u88 88),Z2826,Z2826⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R Z647 u78 78),Z5346,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u102 Z1902 102),(R Z6380 u82 82),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3029 57),Z4614⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5516,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2223,(R Z6756 u68 68),Z2223,Z2223⟩,Z3322,Z4872⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4986 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1499,Z5700,Z1499,Z1499⟩,⟨(R u116 Z2640 116),(R Z7071 u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3719⟩,⟨⟨(R Z490 u106 106),(R Z5227 u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u42 Z1726 42),(R Z5984 u68 68),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2868,(R (R Z7584 u83 83) u88 88),Z2868,Z2868⟩,(R (R Z4060 u14 14) u78 78)⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R Z5423 u45 45),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6508 u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4743 u14 14) u45 45) u78 78)⟩,⟨⟨(R u8 Z1202 8),(R Z5570 u48 48),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u42 Z2256 42),(R Z6788 u68 68),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3425,Z4893⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5023 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1581,(R (R Z5817 u45 45) u48 48),Z1581,Z1581⟩,⟨(R u116 Z2704 116),Z7141,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3806⟩,⟨⟨Z543,(R (R Z5285 u45 45) u48 48),Z543,Z543⟩,⟨Z1813,(R Z6026 u68 68),Z1813,Z1813⟩,⟨(R u116 Z2921 116),(R Z7714 u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R (R Z4110 u14 14) u78 78)⟩,⟨⟨(R Z886 u20 20),Z5445,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z2070 102),Z6614,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3203 126),Z4783⟩,⟨⟨Z1282,Z5596,Z1282,Z1282⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6832 u68 68) u88 88),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3505,(R (R (R Z4929 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R (R Z5039 u14 14) u48 48) u78 78),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1603,(R Z5837 u45 45),Z1603,Z1603⟩,⟨Z2766,(R Z7203 u82 82),Z2766,Z2766⟩,Z3858⟩,⟨⟨(R Z571 u28 28),Z5313,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1839 u52 52),(R Z6184 u83 83),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2957 121),Z7808,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4390 u45 45)⟩,⟨⟨Z1054,(R Z5488 u48 48),Z1054,Z1054⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6734 u68 68) u82 82),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3291 126),Z4826⟩,⟨⟨(R Z1364 u28 28),(R Z5637 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6863 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575,(R (R Z4947 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4972 u14 14) u48 48) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1464,(R (R Z5680 u45 45) u48 48),Z1464,Z1464⟩,⟨(R (R Z2585 u54 54) u58 58),Z6942,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3653⟩,⟨⟨(R u65 Z427 65),(R Z5200 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1678 1),(R Z5958 u68 68),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z7439 u88 88),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,Z4002⟩,⟨⟨(R u71 Z733 71),Z5354,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,(R (R Z6408 u83 83) u88 88),Z1923,Z1923⟩,(R u57 Z3033 57),Z4674⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5523,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2236 u111 111),(R Z6760 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3326,(R Z4877 u45 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4990 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1539 126),Z5704,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2647 116),(R Z7079 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3775⟩,⟨⟨Z503,Z5242,Z503,Z503⟩,⟨(R u102 Z1750 102),(R Z5996 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2874,(R Z7614 u83 83),Z2874,Z2874⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5428,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u71 Z2013 71),(R Z6518 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 (R u92 Z3106 92) 116),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R u57 Z1242 57),Z5577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,(R (R (R Z6795 u68 68) u82 82) u88 88),Z2273,Z2273⟩,Z3437,Z4898⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5027 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1588,(R (R Z5821 u45 45) u48 48),Z1588,Z1588⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7151,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3824⟩,⟨⟨Z547,(R Z5289 u45 45),Z547,Z547⟩,⟨Z1817,(R Z6052 u83 83),Z1817,Z1817⟩,⟨(R u57 Z2945 57),(R Z7729 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4118 u14 14) u78 78)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5453,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6638,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u126 (R Z3210 u110 110) 126),Z4800⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5620,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R (R Z6836 u68 68) u88 88) u111 111),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48)⟩,Z3522,(R (R Z4933 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5043 u14 14) u78 78),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,⟨Z2771,Z7234,Z2771,Z2771⟩,Z3862⟩,⟨⟨(R u92 Z582 92),(R Z5319 u45 45),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u116 Z1847 116),(R Z6252 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2961 121),(R Z7827 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4490⟩,⟨⟨Z1070,Z5496,Z1070,Z1070⟩,⟨(R u42 Z2151 42),(R Z6739 u68 68),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 Z3301 126),Z4833⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),Z5642,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u57 Z2524 57),(R Z6868 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3593,(R (R Z4951 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4976 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1476,(R Z5686 u45 45),Z1476,Z1476⟩,⟨(R Z2611 u82 82),Z7008,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3666⟩,⟨⟨Z436,Z5209,Z436,Z436⟩,⟨(R u65 Z1695 65),(R Z5968 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2855,Z7464,Z2855,Z2855⟩,Z4026⟩,⟨⟨(R u71 Z745 71),(R Z5392 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1957 102),(R Z6452 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3055 121),Z4702⟩,⟨⟨(R Z1127 u82 82),Z5530,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2241 u111 111),(R Z6775 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3335,(R Z4883 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4996 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R (R Z5789 u45 45) u48 48),Z1553,Z1553⟩,⟨(R u116 Z2693 116),(R (R Z7096 u83 83) u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3782⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5246,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1765,(R Z6004 u68 68),Z1765,Z1765⟩,⟨Z2878,Z7669,Z2878,Z2878⟩,(R (R (R Z4090 u14 14) u45 45) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5435 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2024 u111 111),Z6572,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u126 (R u121 Z3155 121) 126),Z4769⟩,⟨⟨(R u121 Z1268 121),Z5583,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2285,(R (R Z6811 u68 68) u83 83),Z2285,Z2285⟩,Z3488,Z4902⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1592,(R Z5827 u45 45),Z1592,Z1592⟩,⟨Z2719,Z7157,Z2719,Z2719⟩,Z3829⟩,⟨⟨Z553,Z5299,Z553,Z553⟩,⟨Z1822,Z6068,Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z7775,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4224 u45 45)⟩,⟨⟨Z1023,Z5476,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R (R Z6720 u68 68) u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3233 u61 61) u64 64),Z4810⟩,⟨⟨(R u92 Z1317 92),Z5624,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2500,(R Z6852 u68 68),Z2500,Z2500⟩,Z3563,(R (R Z4937 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z5047 u14 14) u78 78),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2807 126),Z7261,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3868⟩,⟨⟨(R Z594 u68 68),Z5326,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u116 Z1861 116),(R Z6306 u88 88),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 (R u121 Z2992 121) 126),Z4504⟩,⟨⟨Z1075,Z5502,Z1075,Z1075⟩,⟨Z2194,(R Z6744 u68 68),Z2194,Z2194⟩,(R u126 Z3305 126),Z4837⟩,⟨⟨(R u92 (R u84 Z1428 84) 92),Z5646,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2541 121),(R (R Z6875 u68 68) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609,(R (R Z4957 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4982 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1495,Z5696,Z1495,Z1495⟩,⟨Z2632,Z7044,Z2632,Z2632⟩,Z3712⟩,⟨⟨(R Z461 u14 14),Z5218,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5976 u68 68) u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2862,Z7485,Z2862,Z2862⟩,Z4042⟩,⟨⟨(R u8 Z775 8),(R Z5402 u48 48),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R u102 Z1969 102),(R Z6500 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z3059 121),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u71 Z1175 71),(R Z5562 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u42 Z2246 42),(R Z6784 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3373,(R Z4888 u48 48)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5000 u14 14) u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1566,Z5810,Z1566,Z1566⟩,⟨(R u116 Z2698 116),(R Z7121 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3789⟩,⟨⟨Z531,Z5255,Z531,Z531⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6012 u68 68),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7704 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z873,Z5439,Z873,Z873⟩,⟨(R u102 Z2059 102),Z6588,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u126 Z3197 126),(R Z4776 u45 45)⟩,⟨⟨(R u121 Z1276 121),(R Z5590 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2290 u106 106),(R Z6822 u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3498,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5035 u14 14) u45 45) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1598,(R Z5833 u45 45),Z1598,Z1598⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7167 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩,⟨⟨Z561,Z5306,Z561,Z561⟩,⟨Z1829,Z6086,Z1829,Z1829⟩,⟨(R u121 Z2953 121),Z7790,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4338 u45 45)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5482 u45 45),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z2131 u106 106),(R Z6726 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3259,Z4817⟩,⟨⟨Z1355,(R Z5628 u45 45),Z1355,Z1355⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6858 u68 68),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3569,(R (R Z4943 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z5051 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u92 Z1644 92),Z5864,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7277,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3882⟩,⟨⟨Z638,Z5339,Z638,Z638⟩,⟨(R (R (R (R Z1895 u5 5) u38 38) u39 39) u45 45),Z6348,(R (R (R (R Z1895 u5 5) u38 38) u39 39) u45 45),(R (R (R (R Z1895 u5 5) u38 38) u39 39) u45 45)⟩,(R u57 Z3019 57),(R Z4594 u48 48)⟩,⟨⟨Z1082,Z5508,Z1082,Z1082⟩,⟨Z2207,(R Z6749 u68 68),Z2207,Z2207⟩,Z3318,Z4847⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),Z5650,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2548 121),(R Z6890 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615,(R (R Z4961 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4966 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1443 92),Z5677,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2570,Z6913,Z2570,Z2570⟩,Z3633⟩,⟨⟨(R u65 Z421 65),(R (R Z5056 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5872,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R Z7407 u82 82),Z2827,Z2827⟩,Z3982⟩,⟨⟨(R Z649 u78 78),Z5347,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u102 Z1903 102),(R Z6400 u82 82),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3030 57),Z4618⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5518,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2224,(R Z6757 u68 68),Z2224,Z2224⟩,Z3323,Z4873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4987 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1530 126),Z5701,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2642 116),Z7074,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3756⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5231,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1735 u38 38),(R (R Z5986 u68 68) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2869,(R Z7601 u83 83),Z2869,Z2869⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z5425,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6512 u88 88),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4744 u14 14) u48 48) u78 78)⟩,⟨⟨(R (R Z1204 u20 20) u23 23),(R Z5571 u48 48),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u42 Z2257 42),(R Z6789 u68 68),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3427,Z4894⟩⟩,⟨⟨⟨Z247,(R (R Z5024 u14 14) u78 78),Z247,Z247⟩,⟨Z1582,(R (R Z5818 u45 45) u48 48),Z1582,Z1582⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7145,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3809⟩,⟨⟨Z544,(R Z5286 u45 45),Z544,Z544⟩,⟨Z1814,(R Z6028 u68 68),Z1814,Z1814⟩,⟨(R Z2928 u88 88),(R (R Z7715 u88 88) u111 111),(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R (R Z4112 u14 14) u78 78)⟩,⟨⟨(R Z887 u20 20),Z5449,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2081 u72 72),Z6632,(R Z2081 u72 72),(R Z2081 u72 72)⟩,(R u126 Z3204 126),Z4790⟩,⟨⟨Z1288,Z5597,Z1288,Z1288⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6833 u68 68) u88 88),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3517,(R (R (R Z4930 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R (R Z5040 u14 14) u48 48) u78 78),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1604,(R Z5846 u48 48),Z1604,Z1604⟩,⟨Z2767,(R (R Z7204 u82 82) u88 88),Z2767,Z2767⟩,Z3859⟩,⟨⟨(R u92 Z575 92),Z5314,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1843 u52 52),(R Z6190 u88 88),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2958 121),(R Z7809 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4434⟩,⟨⟨Z1056,(R Z5493 u48 48),Z1056,Z1056⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6735 u68 68) u83 83),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3292 126),Z4829⟩,⟨⟨(R u92 Z1373 92),Z5638,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2515 57),(R Z6864 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579,(R (R Z4948 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4973 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5682 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6985 u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u65 Z428 65),Z5203,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5960 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,(R Z7440 u88 88),Z2852,Z2852⟩,Z4014⟩,⟨⟨(R u71 Z736 71),Z5362,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1951 102),(R Z6418 u83 83),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3034 57),Z4682⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5524 u45 45),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2237 u111 111),(R (R Z6761 u68 68) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3327,(R Z4878 u45 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4993 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u126 Z1541 126),Z5705,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,(R Z7083 u82 82),Z2651,Z2651⟩,Z3776⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5243,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u102 Z1751 102),(R Z5998 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2875,Z7656,Z2875,Z2875⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨(R u71 Z2016 71),(R Z6520 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 (R u92 Z3115 92) 116),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u57 Z1244 57),Z5578,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2274,(R (R Z6802 u68 68) u82 82),Z2274,Z2274⟩,Z3443,Z4899⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5028 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1589,(R Z5823 u45 45),Z1589,Z1589⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7153,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3826⟩,⟨⟨Z548,(R Z5290 u45 45),Z548,Z548⟩,⟨Z1818,Z6056,Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z7769,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5473 u45 45),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2097 57),(R Z6713 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3211,Z4804⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5621,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2497,(R Z6848 u68 68),Z2497,Z2497⟩,Z3528,(R (R Z4934 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5044 u14 14) u78 78),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5857,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u126 Z2800 126),(R Z7241 u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩,⟨⟨(R u92 Z584 92),(R Z5320 u48 48),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u116 Z1850 116),Z6260,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2962 121),Z7829,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4494⟩,⟨⟨Z1072,Z5497,Z1072,Z1072⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6740 u68 68),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u126 Z3302 126),Z4834⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),Z5643,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u57 Z2525 57),(R Z6870 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3594,(R (R Z4952 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4977 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1481,(R Z5690 u48 48),Z1481,Z1481⟩,⟨Z2613,Z7018,Z2613,Z2613⟩,Z3668⟩,⟨⟨Z440,Z5210,Z440,Z440⟩,⟨(R u65 Z1698 65),(R Z5970 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2856,(R Z7465 u111 111),Z2856,Z2856⟩,Z4030⟩,⟨⟨(R u71 Z748 71),(R Z5395 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1962 102),Z6460,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z3056 121),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5531,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2242,(R (R Z6779 u68 68) u82 82),Z2242,Z2242⟩,Z3337,(R Z4885 u48 48)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4997 u14 14) u78 78),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1554,(R Z5798 u48 48),Z1554,Z1554⟩,⟨(R u116 Z2695 116),(R Z7103 u83 83),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3783⟩,⟨⟨Z522,Z5249,Z522,Z522⟩,⟨Z1773,(R Z6006 u68 68),Z1773,Z1773⟩,⟨Z2888,(R Z7682 u111 111),Z2888,Z2888⟩,(R (R (R Z4092 u14 14) u45 45) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5436 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,(R u126 (R u121 Z3156 121) 126),Z4771⟩,⟨⟨(R u121 Z1270 121),Z5585,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2286,(R (R Z6814 u68 68) u83 83),Z2286,Z2286⟩,Z3489,Z4903⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1594,(R Z5828 u45 45),Z1594,Z1594⟩,⟨Z2735,Z7159,Z2735,Z2735⟩,Z3830⟩,⟨⟨Z555,Z5300,Z555,Z555⟩,⟨Z1823,Z6070,Z1823,Z1823⟩,⟨(R u121 Z2950 121),Z7777,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4230⟩,⟨⟨Z1032,Z5479,Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R Z6723 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3234 u61 61) u64 64),Z4811⟩,⟨⟨(R u92 Z1326 92),(R (R Z5625 u45 45) u48 48),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6853 u68 68) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3564,(R (R Z4938 u14 14) u78 78)⟩⟩,⟨⟨⟨Z387,(R (R Z5048 u14 14) u78 78),Z387,Z387⟩,⟨(R u92 Z1633 92),Z5861,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u126 Z2809 126),Z7265,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩,⟨⟨Z599,Z5327,Z599,Z599⟩,⟨(R Z1866 u68 68),(R Z6308 u88 88),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u126 (R u121 Z2996 121) 126),Z4506⟩,⟨⟨Z1076,Z5505,Z1076,Z1076⟩,⟨Z2196,(R (R Z6745 u68 68) u111 111),Z2196,Z2196⟩,(R u126 Z3306 126),Z4840⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),Z5647,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u121 Z2542 121),(R (R Z6878 u68 68) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611,(R (R (R Z4958 u14 14) u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4983 u14 14) u45 45) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1496,Z5697,Z1496,Z1496⟩,⟨(R Z2634 u52 52),Z7045,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3713⟩,⟨⟨(R Z487 u78 78),Z5221,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1712,(R (R Z5978 u68 68) u83 83),Z1712,Z1712⟩,⟨Z2864,(R Z7535 u82 82),Z2864,Z2864⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨Z791,Z5409,Z791,Z791⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6502 u88 88),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z3060 121),(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u8 Z1196 8),(R Z5563 u45 45),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2250,(R Z6785 u68 68),Z2250,Z2250⟩,Z3413,Z4889⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5001 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5811,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7123 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3801⟩,⟨⟨Z538,Z5257,Z538,Z538⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6014 u68 68),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u116 Z2909 116),(R Z7705 u88 88),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R Z4102 u14 14) u78 78)⟩,⟨⟨Z882,Z5440,Z882,Z882⟩,⟨Z2061,(R Z6592 u111 111),Z2061,Z2061⟩,(R u126 Z3199 126),Z4779⟩,⟨⟨(R u121 Z1277 121),Z5593,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u106 106),(R Z6825 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3500,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1600,(R Z5834 u45 45),Z1600,Z1600⟩,⟨Z2757,Z7169,Z2757,Z2757⟩,Z3837⟩,⟨⟨Z564,Z5308,Z564,Z564⟩,⟨Z1831,(R Z6126 u88 88),Z1831,Z1831⟩,⟨(R u121 Z2954 121),Z7793,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4340 u45 45)⟩,⟨⟨Z1050,(R Z5485 u45 45),Z1050,Z1050⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6727 u68 68),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R Z3260 u111 111),(R Z4818 u45 45)⟩,⟨⟨Z1358,(R Z5629 u45 45),Z1358,Z1358⟩,⟨(R Z2506 u110 110),(R Z6859 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3570,(R (R (R Z4944 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5052 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1651 92),Z5866,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u126 Z2816 126),Z7283,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨Z641,Z5340,Z641,Z641⟩,⟨(R (R (R Z1897 u5 5) u39 39) u45 45),(R (R Z6352 u82 82) u83 83),(R (R (R Z1897 u5 5) u39 39) u45 45),(R (R (R Z1897 u5 5) u39 39) u45 45)⟩,(R u57 Z3020 57),Z4598⟩,⟨⟨Z1088,Z5509,Z1088,Z1088⟩,⟨Z2213,(R (R Z6751 u68 68) u83 83),Z2213,Z2213⟩,Z3319,Z4848⟩,⟨⟨(R u92 (R u84 Z1437 84) 92),Z5651,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2550 121),Z6902,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616,(R (R Z4962 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24800 ok24800)
