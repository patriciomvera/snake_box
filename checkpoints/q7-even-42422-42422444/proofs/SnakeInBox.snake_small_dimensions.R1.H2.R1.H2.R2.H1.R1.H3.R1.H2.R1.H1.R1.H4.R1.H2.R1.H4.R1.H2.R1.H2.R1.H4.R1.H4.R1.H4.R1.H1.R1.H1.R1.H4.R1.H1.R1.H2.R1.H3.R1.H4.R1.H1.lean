import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33568 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 8781623044573571514400) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1117024657037197336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 119859653066816) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780423) (lf 7231844327605877866504) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 221195) (lf 128651921014795) (lf 7969885249331675054128) (lf 221195)) (node (lf 12416508069) (lf 8855446047466539712540) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 8781587002582412951560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 9371927868729675431980) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 9150666053121420951658) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161176) (lf 828747003763834900) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 1116978477548142616) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 9371927873127721943092) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 134703731900490) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 936849887629803542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204359) (lf 3391845) (lf 7969930278730879074340) (lf 1204359)) (node (lf 1335331) (lf 6715425576528734748700) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 9150593972437638709312) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 6272640657369000624136) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 810733698323546123) (lf 1071965575314260038) (lf 95118293049477)) (node (lf 1515657) (lf 8264952087519248678956) (lf 1515657) (lf 1515657)) (node (lf 14027366541) (lf 131956831289446) (lf 14027366541) (lf 14027366541)) (node (lf 9372022478413690945710) (lf 7969660049559096819724) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9150638997438796218412) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 1103496267042521096) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 828753600833699860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286173) (lf 1035926877187244056) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 9150666023434607001652) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1103500669518282826) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8781623039076013375510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 55528894341157) (lf 9150404801462079504412) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 123159530176596) (lf 6778691653) (lf 6778691653)) (node (lf 130307900334251) (lf 7231916385199915925512) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1187975) (lf 954857684640038919) (lf 8781541999571487998020) (lf 1187975)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371454885892) (lf 1026940568519524363) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320592) (lf 105565196386356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288921) (lf 134702523662358) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))) (node (node (lf 87971467526284) (lf 1116998268757737496) (lf 87971467526284) (lf 87971467526284)) (node (lf 532509) (lf 123157516910646) (lf 532509) (lf 532509)) (node (lf 123709957996704) (lf 7969624018563054534664) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 7969732118148251156512) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3539321) (lf 7969876238833885413418) (lf 73735)) (node (lf 8412526040113556504708) (lf 8634031075386093895708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973270597) (lf 8855446078252865290324) (lf 5973270597) (lf 5973270597)) (node (lf 1941733) (lf 7969849198544423469064) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 864790093561856052) (lf 8191327260602071187536) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8855392013067104190508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7584096337) (lf 8855473106447699329120) (lf 7584096337) (lf 7584096337)) (node (lf 2007221) (lf 7453376395475658784780) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 1080992562489983082) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 134702523793446) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 7305649325995941199894) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 16107044888) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 9150620988537844842550) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 1071957877122252832) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 7969759141945038684196) (lf 286731)) (node (lf 123705863954589) (lf 6715389547731715719196) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389089) (lf 128655746220096) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219110) (lf 7969714090555602108424) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 98965106622488) (lf 8781623053369664536624) (lf 1269899)) (node (lf 12416508041) (lf 9150620974244193681436) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 139652607492186) (lf 14698504387) (lf 14698504387)) (node (lf 140203773485287) (lf 5682263784414951669772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1204243) (lf 954868683179196480) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8855446056262632734764) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1103463281693196296) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 828750302298767380) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 954857684640038936) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9150593965840568942644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862875) (lf 1103492972131467326) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7305766419586253045782) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3539301) (lf 828759099599880230) (lf 1335435)) (node (lf 2886000675) (lf 8043591149838238384156) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8855464081656258527296) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 7305658325498614562824) (lf 1974501) (lf 1974501))) (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 999917876880851032) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 8855247897879028072492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114362766885004) (lf 139653681234026) (lf 114362766885004) (lf 114362766885004)) (node (lf 202317723713584) (lf 6272568601973985820684) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 9372062976718496792620) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070630109332) (lf 1103463281961631756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204243271870) (lf 7453277320681902964756) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 15944730714125) (lf 1144013269854748696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116998273120780468) (lf 105565330604086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8043645193033766928412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369674949) (lf 131955623329876) (lf 15369674949) (lf 15369674949)) (node (lf 131407411765419) (lf 7969786148149640167432) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 11543085067) (lf 8191327254005001420868) (lf 1302667)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8855491117547673960538) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 1117012562409111563) (lf 99516339626117) (lf 99516339626117)) (node (lf 11289650596080848748562) (lf 8486367063997741006900) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 136354476007636) (lf 1103500666028621846) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 8191246162823429537812) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1008922871206674456) (lf 4228128799) (lf 4228128799)) (node (lf 1423172670111186972) (lf 131953610063926) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 6913040483) (lf 6051198663690790535176) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 6494019613846566944800) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3359103) (lf 7969930282029413957674) (lf 1122439)) (node (lf 10846928735012479320070) (lf 119857237147676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270537) (lf 9150611997831264501844) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 12080701492) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 9371999954911015813216) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 7969903243938975268876) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 1117024658043895920) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319140) (lf 125356405981236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 1103500667102363686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7231871356900223533078) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 1053962166686400536) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117039) (lf 9371999931821271629878) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7453367399271520305184) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 7305766427282834440228) (lf 548899)) (node (lf 123708011454621) (lf 8043555121041219354652) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624272048) (lf 8265123235300205346880) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 1105944) (lf 891820490707484740) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 9150666010240467468316) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485231) (lf 6272559594774731063308) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 1053947873035026443) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8634103141776224976940) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 1999084) (lf 7969714097152671875092) (lf 1999084) (lf 1999084))) (node (node (lf 10671595675) (lf 1053936877918584856) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 8855464075059188760628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612367) (lf 1103496271069052996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 8191237156723686408214) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3359083) (lf 891813892429758502) (lf 1597603)) (node (lf 11476983971) (lf 8633886960198017777692) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 1080949679992307719) (lf 7674737351848366751806) (lf 385035)) (node (lf 129204361732267) (lf 7822239236948668891180) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 7674521151578461880332) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 15301640203) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 8264961099116549947444) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 1116992771199516696) (lf 88521223397525) (lf 88521223397525)) (node (lf 12013887643) (lf 116560447045686) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738332016672) (lf 6124949611188743929864) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244331) (lf 891813891624452122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 8781587019075087368230) (lf 13221568645)) (node (lf 12148056227) (lf 8633941003393546321948) (lf 12148056227) (lf 12148056227)) (node (lf 6912860231) (lf 8412697198885266473044) (lf 6912860231) (lf 6912860231)) (node (lf 1062978719843958954) (lf 891813890416492552) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 1008900880973791239) (lf 8781560015069509140550) (lf 1433735)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9372026973210245202010) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7305703363693911605260) (lf 2023603) (lf 2023603))) (node (node (lf 810733704834072708) (lf 1080987064931844192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 9371810779537410097204) (lf 12148170899) (lf 12148170899)) (node (lf 16644833497) (lf 1103490771094913056) (lf 16644833497) (lf 16644833497)) (node (lf 3326217) (lf 7305604289999667413014) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1080980466318344216) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 8634058111277509328950) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024067) (lf 7010429355525432049672) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 7453277327278972731424) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3473791) (lf 972878686393663536) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352457) (lf 9150621005030519259220) (lf 5973352457) (lf 5973352457)) (node (lf 69826438324327) (lf 7969885227341442498568) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 1026919677798285323) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 9371981942711529554020) (lf 15101206673) (lf 15101206673)) (node (lf 17114800375) (lf 6051207677487115059220) (lf 17114800375) (lf 17114800375))) (node (node (lf 819742003734659206) (lf 864776894657298456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 1103489672657010736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293461) (lf 7969759134248457289750) (lf 3293461) (lf 3293461))) (node (node (lf 35736342749213) (lf 1117015860944044056) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325175) (lf 8043735284817523802176) (lf 17114325175) (lf 17114325175)) (node (lf 195719848296484) (lf 7969669054559328321544) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 8781532972581023940640) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 7969876235535350530084) (lf 1204357)) (node (lf 1008911880453079196) (lf 8633850931400998748188) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 7305649318299359805448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940485) (lf 136347495104523) (lf 909835988728627270) (lf 9731940485)) (node (lf 1351817) (lf 7084360466799689891884) (lf 1351817) (lf 1351817)) (node (lf 15906463941) (lf 131956697071716) (lf 15906463941) (lf 15906463941)) (node (lf 9372026984762366017710) (lf 7231790286609372577804) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 8855473077860397006892) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544182333624451366932) (lf 1103486371437723656) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640382) (lf 7305649324896429572116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698127515) (lf 864790088797028376) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297269) (lf 9150620987438333214772) (lf 136901614297269) (lf 136901614297269)) (node (lf 1144037465621479582) (lf 1103496271203270726) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 999900283486847014) (lf 1409359877)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9150666030031676768320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7674611221371986198536) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 810742499986800684) (lf 7453376426261984362564) (lf 647199)) (node (lf 15772016811) (lf 8633895976193365557292) (lf 15772016811) (lf 15772016811)) (node (lf 7449747535) (lf 9371954915616207143002) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919390896) (lf 7305604284502109274124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801122309) (lf 16107266160) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 8855256909476329340980) (lf 12953460881) (lf 12953460881)) (node (lf 8120901717) (lf 134702523645972) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 7305766418486741418004) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1026926274868150296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11946770586) (lf 8855392018564662329398) (lf 11946770586) (lf 11946770586)) (node (lf 123710025113761) (lf 7231754255613330292744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 7674737332057157451802) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7969786166841337839658) (lf 11074183301)) (node (lf 12148056197) (lf 116558702215196) (lf 12148056197) (lf 12148056197)) (node (lf 126457193447558) (lf 9371927890719907987540) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726061) (lf 999900281473581064) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 1080958476085461003) (lf 8191327255104513048646) (lf 1695919)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 8855464099248444571744) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 7969849200743446724620) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230220957683957892) (lf 1080989262411497483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 8412670159695316156468) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1103490771363348516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7674566193072293806102) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 15033171992) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608588390430) (lf 9371954895824997842998) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 882806692772347936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907717) (lf 85770966892555) (lf 7674728336952530599984) (lf 9731907717)) (node (lf 15503581351) (lf 8855419025868775440412) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 9371999948313946046548) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7969903241739952013320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 1144013269854748679) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8412697176895033917484) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 9372063007504822370404) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 7231799298206673846292) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768329) (lf 1026906483658555416) (lf 18143619768329) (lf 18143619768329)) (node (lf 65424633159703) (lf 8486484157588052852788) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 1103500667773452336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 1144039658134208536) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551833759) (lf 8634031095177303195712) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074083391570215076) (lf 7674539163777948139528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 8191246169420499304480) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 828753601907441700) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1144046255204073496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362477601) (lf 123158187999296) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 7305631303900850290696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 136348502523915) (lf 8191246178216592326704) (lf 352267)) (node (lf 1368229) (lf 9371954881531346681884) (lf 1368229) (lf 1368229)) (node (lf 13893198019) (lf 128657491050586) (lf 13893198019) (lf 13893198019)) (node (lf 140203907735783) (lf 8191327221019652587528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 1026920777309929483) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9372063010803357253738) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 6051252713483388846100) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233353) (lf 1144000075715018776) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 8412724202890844700724) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 134704134553680) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522841) (lf 972878684648833046) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335431) (lf 3424613) (lf 8781623046772594769956) (lf 1335431)) (node (lf 2617548835) (lf 7084360458003596869660) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 9371954901322555981888) (lf 5570617411) (lf 5570617411)) (node (lf 16712081639) (lf 6494001586253917896712) (lf 16712081639) (lf 16712081639))) (node (node (lf 10537246853) (lf 864776899422322716) (lf 972888582535184458) (lf 10537246853)) (node (lf 828759099600830600) (lf 8412526040109193527340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906513037) (lf 139653412798566) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 8191020978444014092300) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1053958868151468039) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 9371999926323713490988) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1103500665089097736) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310257855) (lf 7305658332095684329492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888236565) (lf 1053941275965161496) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 9372026952319524274228) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 828750302701420570) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 7674728331454972461094) (lf 4630618117)) (node (lf 55528894275589) (lf 9371765730346996776988) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 125358553464916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307900137643) (lf 7305703361494888349704) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 954857684640038923) (lf 7969903274725300846660) (lf 1302673)) (node (lf 3288703019) (lf 105564659515436) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 9371972930014716657754) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 7305649320498383061004) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 1053962168632688730) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8043645206227906461748) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1103489670912180246) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1144019866924613656) (lf 1302559) (lf 1302559)) (node (lf 434221) (lf 125356540198966) (lf 434221) (lf 434221)) (node (lf 1013431976446263456) (lf 8190984947447971807240) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 828753601639006240) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3187075) (lf 7674737340853250474026) (lf 188423)) (node (lf 1368103) (lf 8855392004271011168284) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 9150593983432754987092) (lf 4765294601) (lf 4765294601)) (node (lf 15906676909) (lf 7305793433487435923464) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 864790088797028363) (lf 8781650092559614853200) (lf 3288473613)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965201) (lf 9150621011627589025888) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 7674737324360576057356) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1117021359509012586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973740181) (lf 9371900851529957670964) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 1103489671985922086) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 7674584207470803320854) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 16643981336) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 9371981917422762115126) (lf 17114341567) (lf 17114341567)) (node (lf 15772442819) (lf 6051207670890045292552) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 7305766425083811184672) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 7305703376888051138596) (lf 548875)) (node (lf 123708011454623) (lf 7084324429206577840156) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 131954281152576) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 8191075019440519381000) (lf 16040911075) (lf 16040911075))) (node (node (lf 1400971) (lf 100064618266648) (lf 8781650074967428808752) (lf 1400971)) (node (lf 1515687) (lf 8855491083462813499420) (lf 1515687) (lf 1515687)) (node (lf 15772246211) (lf 125359358771296) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994831) (lf 5903624713299868942348) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1103464381204840456) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 7231844334202947633172) (lf 16711884985) (lf 16711884985))) (node (node (lf 10404098780955983101962) (lf 11543085080) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925158) (lf 9371954894725486215220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 1103496270666399806) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3408231) (lf 7305703377987562766374) (lf 1597579)) (node (lf 11476967587) (lf 8264952078723155656732) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 7674593206973476683784) (lf 2040037) (lf 2040037))) (node (node (lf 253969) (lf 1008892087498440732) (lf 1071975470918910040) (lf 253969)) (node (lf 90068884478223274941366282) (lf 9150395803058917769260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332376204) (lf 136355548954736) (lf 129756332376204) (lf 129756332376204)) (node (lf 1657386792661942320) (lf 6493929530858903093260) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607919) (lf 7084369478396991160372) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 1103478675124649996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204243140798) (lf 7674638249566820237332) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1946378261) (lf 864791188308672536) (lf 1946378261) (lf 1946378261)) (node (lf 12819259563) (lf 8265006136212335362102) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457315920) (lf 5534653800828964536328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 7305658335394219212826) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 7969885243834116915238) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 8265006121918684200988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295801989) (lf 136353669906516) (lf 14295801989) (lf 14295801989)) (node (lf 1071986469458690250) (lf 8191147077034557440008) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 11543863340) (lf 7674755370644922777670) (lf 1433739)) (node (lf 3288703013) (lf 8486367059599694495788) (lf 3288703013) (lf 3288703013)) (node (lf 14966989007) (lf 9150639022727563657306) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 1144034161180262490) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 8633941016587685855284) (lf 12282405043) (lf 12282405043)) (node (lf 15034163412) (lf 1103490770692259866) (lf 15034163412) (lf 15034163412)) (node (lf 3227913) (lf 7674755343157132083220) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1026937269984591896) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 6124985639985762959368) (lf 7181475939) (lf 7181475939)) (node (lf 3277117) (lf 7305676353091263610912) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1237127) (lf 3383707) (lf 8781623050071129653290) (lf 1237127)) (node (lf 10847144907794593103878) (lf 125354795368476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973352517) (lf 9371972926716181774420) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 12080734260) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 9372026976508780085344) (lf 16174948559) (lf 16174948559)) (node (lf 8523800679) (lf 7969930265536739541004) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871553228934) (lf 1117024657037197323) (lf 86871553228934) (lf 86871553228934)) (node (lf 1098979476296319124) (lf 126455917625396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 1103496269324222506) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 1026943867054456856) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117023) (lf 9150666024534118629430) (lf 140200686117023) (lf 140200686117023)) (node (lf 195719848542276) (lf 7231799291609604079624) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162443) (lf 7674728328156437577760) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 7969849213937586257956) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8264916049926136627228) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624272032) (lf 8412697187890150195264) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911015) (lf 6493992579054663139336) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887580933094851559428) (lf 123154362794008) (lf 936856486981271620) (lf 9887580933094851559428)) (node (lf 1450149) (lf 9372026939125384740892) (lf 1450149) (lf 1450149)) (node (lf 14027415749) (lf 139653010145376) (lf 14027415749) (lf 14027415749)) (node (lf 140203773452495) (lf 6493920523659648335884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422740499) (lf 1053947875249963072) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 9150611975841031946284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1103475376321282056) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087))) (node (node (lf 120407194837147) (lf 1080958476085461016) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150611980239078457396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612319) (lf 1103500669115629636) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 7453376400973216923670) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 909828290939273254) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8855247889082935050268) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8855491103254022799424) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 828755799051681800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 1116978477548142603) (lf 7969885257028256448574) (lf 647179)) (node (lf 11611234467) (lf 100067101294636) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 8634085152666482901082) (lf 5436465227) (lf 5436465227)) (node (lf 16175177937) (lf 7969669056758351577100) (lf 16175177937) (lf 16175177937))) (node (node (lf 46730922074117) (lf 15436144742) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751766673) (lf 8412535051706494795828) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1103496267310956556) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 954868679756480536) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752142506) (lf 8412670160794827784246) (lf 12752142506) (lf 12752142506)) (node (lf 1585320401054597152) (lf 6272523563778688778248) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 12148121765) (lf 8855301932278463594524) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 909828288926007304) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 7969930297422576746566) (lf 1695879)) (node (lf 97318390292621) (lf 9371810775139363586092) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9372063002007264231514) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7969786150348663422988) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 1117015861950873696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499315) (lf 116560312827956) (lf 1499315) (lf 1499315)) (node (lf 136354476007636) (lf 1103496268653133856) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178765) (lf 828750302432985110) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1117009263874179096) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 8855419040162426601526) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181459491) (lf 7231790284410349322248) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677795333) (lf 3506559) (lf 7305766433879904206896) (lf 1677795333)) (node (lf 11745419427) (lf 136349911810076) (lf 11745419427) (lf 11745419427)) (node (lf 1477229061658427460) (lf 9371981933915436531796) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 61030076833839) (lf 8191246156226359771144) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9731940489) (lf 1053941275965161483) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 9150639028225121796196) (lf 16174948497) (lf 16174948497)) (node (lf 16712130791) (lf 6124994653782087483412) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 954848888546885656) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 139650057355316) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410617757850) (lf 1103490772168654896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162391) (lf 7231916392896497319958) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749209) (lf 1144037459110920216) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 8265096213702441074752) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 8191029983444245594120) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 7453376406470775062560) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 7674737337554715590692) (lf 1335429)) (node (lf 8265006124671624773776) (lf 8855211860285916020764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 9371927879724791709760) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 7674584199774221926408) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 936857586492899398) (lf 95118293082253)) (node (lf 12416589961) (lf 7822230229749414133804) (lf 12416589961) (lf 12416589961)) (node (lf 13624713357) (lf 136354743648356) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 1008922871206674439) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 9150620983040286703660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 1103489669972656136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 7674584206371291693076) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698143899) (lf 954862082686615576) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 9371981916323250487348) (lf 12953526455) (lf 12953526455)) (node (lf 9371954918371161129118) (lf 1103500669249847366) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 7969930271034297679894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1071957877524906022) (lf 2483101701)) (node (lf 29140078338083) (lf 7822239228152575868956) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 9372026958916594040896) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 7969759126551875895304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 810742494416699403) (lf 7674737355146901635140) (lf 647215)) (node (lf 15771984035) (lf 8855256905078282829868) (lf 15771984035) (lf 15771984035)) (node (lf 5302214727) (lf 8486529214475047567450) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8781343810401557757964) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 16644104312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 9150404814656219037748) (lf 16174817457) (lf 16174817457)) (node (lf 5973385241) (lf 1103489670777962516) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 7674701299961603538964) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 1035933474257109016) (lf 87971467575444) (lf 87971467575444)) (node (lf 104465551409306) (lf 9150539923744552026166) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709622460577) (lf 7305541231908302716936) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 7969885237237047148570) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 891813892698193962) (lf 13221666949)) (node (lf 15369412773) (lf 8265096193911231774748) (lf 15369412773) (lf 15369412773)) (node (lf 126457663250566) (lf 8412724220483030745172) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177957) (lf 1071957875511640072) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 1116987274648551468) (lf 8781623065464292442182) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7305793435686459179020) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519248516) (lf 1144039658134208523) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 1103496268921569316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070564040734) (lf 9150611981338590085174) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789603) (lf 7969660047360073564168) (lf 15369789603) (lf 15369789603)) (node (lf 3293509) (lf 891813892027105312) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79174032212100) (lf 1105931) (lf 7969876242132420296752) (lf 79174032212100)) (node (lf 15503646887) (lf 8412724189696705167388) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 9150666041026793046100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361574202983892762670) (lf 8191264170624869285896) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 1144013269854748683) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 8634058105779951190060) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9150639029324633423974) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 8634058110177997701172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 1103512762401538096) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293463) (lf 855785094336987158) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 1117019159478976536) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588483047582) (lf 8855392024062220468288) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 6125039683181291503624) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8781541979780278698016) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 7305658340891777351716) (lf 548869)) (node (lf 87046201075363972785569808) (lf 1144050653250650136) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1441187619047604256) (lf 125357211287616) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 65427854647335) (lf 7453205256490795139080) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 614411) (lf 85770966892568) (lf 7969903263730184568880) (lf 614411)) (node (lf 12416589991) (lf 8855464061865049227292) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 140203907735759) (lf 8781623031379431981064) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 9372063014101892137072) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 6125039689778361270292) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454868) (lf 810742494416699416) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107859607) (lf 8634085131775761973300) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382577569822) (lf 134704671424600) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3457381) (lf 828755801064947750) (lf 1597575)) (node (lf 2885984291) (lf 7822230220953321111580) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 8486529200181396406336) (lf 6644359235) (lf 6644359235)) (node (lf 1974503) (lf 828753600028393480) (lf 1974503) (lf 1974503))) (node (node (lf 11610988677) (lf 954848891969896476) (lf 972891881070067792) (lf 11610988677)) (node (lf 1400875) (lf 8486313016404165951532) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 131957099724906) (lf 15906414733) (lf 15906414733)) (node (lf 62129856716849) (lf 8781316788803793485836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1053958870097805396) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1103503963624030216) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773386943) (lf 7674593213570546450452) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236557) (lf 1080962874132037656) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 1103503968992739416) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 7969876236634862157862) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 7822284264148849655836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295802051) (lf 126458065109076) (lf 14295802051) (lf 14295802051)) (node (lf 131407411962059) (lf 7453277314084833198088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 11543085063) (lf 7969930296323065118788) (lf 1433745)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 1080983766396960858) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 8120901657) (lf 1103490770423824406) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 7674737328758622568468) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 14227767320) (lf 2214846491) (lf 2214846491)) (node (lf 434205) (lf 126456051843126) (lf 434205) (lf 434205)) (node (lf 123709555343520) (lf 5534689829625983565832) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359031) (lf 7231871362397781671968) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3219847) (lf 7969885246033140170794) (lf 319495)) (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973352519) (lf 9371954912317672259668) (lf 5973352519) (lf 5973352519)) (node (lf 1941677) (lf 7453367386077380771848) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 954862086109429812) (lf 8781650096957661364312) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9371900847131911159852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 9371981940512506298464) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523817079) (lf 7969885229540465754124) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856673923078) (lf 1117021358502264843) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 1103490771497566246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 17046683672) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 8855491097756464660534) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 6124994647185017716744) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 8191210140623480274976) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7969786163542802956324) (lf 286739)) (node (lf 106113677893777) (lf 7822194192156302082076) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 136352327729216) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 8781370829800298774536) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 105562176487448) (lf 972881985465417790) (lf 1663115)) (node (lf 1368201) (lf 9150638988642703196188) (lf 1368201) (lf 1368201)) (node (lf 15772377291) (lf 128657893703776) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994799) (lf 6051198665889813790732) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 12885426187) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 9371954890327439704108) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 1103469878763061256) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 7305631310497920057364) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590831888008332066826) (lf 981879282806915096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 8486529193584326639668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862863) (lf 1103500668712976446) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293467) (lf 7674728322658879438870) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3424615) (lf 855785095410728998) (lf 1335443)) (node (lf 12013838499) (lf 8412526031313100505116) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 9371972915721065496640) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 7969741112153366380552) (lf 2040049) (lf 2040049))) (node (node (lf 385041) (lf 1026906486007955484) (lf 1071978769453793374) (lf 385041)) (node (lf 10994736874783047434250) (lf 9371756731943835041836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129755929673868) (lf 139654083887216) (lf 129755929673868) (lf 129755929673868)) (node (lf 202317723467824) (lf 7231799293808627335180) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29139004465171) (lf 15033171979) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 7822239241346715402292) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 134702523580428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203706269886) (lf 7969786154746709934100) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888187405) (lf 954863182198259736) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259547) (lf 8633941017687197483062) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457315872) (lf 5903588682303826657288) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7969759136447480545306) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 8191246172719034187814) (lf 10000343173)) (node (lf 10773348927599370608644) (lf 8412580074508629049372) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276495052932) (lf 139652204838996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458690218) (lf 855785093397463048) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 981879285827190828) (lf 7969903275824812474438) (lf 1695883)) (node (lf 26941055082509) (lf 8633941012189639344172) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 9371999951612480929882) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 1035951068926492768) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 8855301945472603127860) (lf 1482931) (lf 1482931)) (node (lf 136354476007636) (lf 1103492969715548186) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260681) (lf 7969930269934786052116) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1035944469373550616) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 139650191573046) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806307) (lf 6493920521460625080328) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 7231916398394055458848) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3408255) (lf 882806693846089776) (lf 1368199)) (node (lf 10847144912192639614982) (lf 126454307012636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436383241) (lf 8634112170965712289876) (lf 5436383241) (lf 5436383241)) (node (lf 69826572574823) (lf 7453376393276635529224) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604689) (lf 981883680853491723) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 8634112179761805312100) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800631) (lf 8781623033578455236620) (lf 8523800631) (lf 8523800631))) (node (node (lf 100065692762246) (lf 1144050653250650123) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098977826827436180) (lf 128654940913716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489244874) (lf 1103500667370799146) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 7674593214670058078230) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1035951066443415576) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 9372026953419035902006) (lf 12819292335) (lf 12819292335)) (node (lf 195719848542244) (lf 7305586267904576503816) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 7969876233336327274528) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7305793448880598712356) (lf 1106053)) (node (lf 864779649745649808) (lf 8412490002516081475612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624206496) (lf 8634058116775067467840) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577781959) (lf 828752500516749320) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652990688889487364) (lf 126452897726488) (lf 972885284000301124) (lf 9887652990688889487364)) (node (lf 12416491657) (lf 9372062967922403770396) (lf 12416491657) (lf 12416491657)) (node (lf 15906513099) (lf 126459138850916) (lf 15906513099) (lf 15906513099)) (node (lf 140203773452463) (lf 828743704692031500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 1116998269764829248) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 9371972904725949218860) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1103478674856214536) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 6125057704176870785044) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537361555) (lf 1116987273641295896) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 9371972909123995729972) (lf 106115288719541) (lf 106115288719541)) (node (lf 1144037465621479630) (lf 1103512763743715396) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244321) (lf 7674737329858134196246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3441003) (lf 936849888703545382) (lf 1089541)) (node (lf 15235113123) (lf 9150395794262824747036) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 9150639008433912496192) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7231889363602151653384) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385031) (lf 1144000075715018759) (lf 8781587032269226901566) (lf 385031)) (node (lf 15772000427) (lf 8043600165833586163756) (lf 15772000427) (lf 15772000427)) (node (lf 5436465223) (lf 8855446081551400173658) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 6272586616372495335436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 15435874315) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 8486322028001467220020) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 972878684514615316) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 12885426200) (lf 86322065875085) (lf 86322065875085)) (node (lf 12752142490) (lf 8486457137089800208438) (lf 12752142490) (lf 12752142490)) (node (lf 123710025179345) (lf 6493884492663606050824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326251) (lf 7305793443383040573466) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 8781623047872106397734) (lf 11074117765)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 113263053914246) (lf 8855419056655101018196) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906726117) (lf 936849886690279432) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 1053936877918584843) (lf 8191291226307494019142) (lf 1433759)) (node (lf 130304007577771) (lf 116559775957036) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 8486529217773582450784) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 891813890684928012) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248530) (lf 1053967664244621323) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388627) (lf 8043735278220454035508) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1103500666699710496) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7231844335302459260950) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1144030862041055256) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 9371927874227233570870) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8781442900588476366880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677860873) (lf 9059893259) (lf 7969849220534656024624) (lf 1677860873)) (node (lf 15503515811) (lf 139648446742556) (lf 15503515811) (lf 15503515811)) (node (lf 1477229060987322376) (lf 8855491114249139077204) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 69826438324303) (lf 8781541966586139164680) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 1080962874132037643) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 139649520484396) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130743) (lf 6493929535256949604372) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 10469212184) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1103492971191943216) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7305703369191469744150) (lf 3211543) (lf 3211543))) (node (node (lf 35736342732825) (lf 1080989262411497496) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 8412670166292385923136) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 828747002958528520) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 7674737335355692335136) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 7969885242734605287460) (lf 1597573)) (node (lf 1008911880453079184) (lf 9150359765465805717532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 7969732104954111623176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537279629) (lf 810733698323546119) (lf 972886383511928902) (lf 10537279629)) (node (lf 1515697) (lf 98967589650476) (lf 1515697) (lf 1515697)) (node (lf 15906463885) (lf 139653278580836) (lf 15906463885) (lf 15906463885)) (node (lf 9372026984762365821102) (lf 7453151215494289850380) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161191059) (lf 1008922871206674443) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 9371981911925203976236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 1103490769484300296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884026638398) (lf 7969732111551181389844) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698111123) (lf 12080021528) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 9150639001836842729524) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621381278) (lf 1103503967784779846) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260709) (lf 8781587010278994346006) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 7305766428382346068006) (lf 4630585349)) (node (lf 55528357404707) (lf 8264961085922410414108) (lf 55528357404707) (lf 55528357404707)) (node (lf 5704818755) (lf 9372062987713613070400) (lf 5704818755) (lf 5704818755)) (node (lf 13355938164155175485482) (lf 8191120055436793167880) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 810742500255236140) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 9150404810258172526636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 8634103167064992415834) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 828750301761896460) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 17046757502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 9371765743541136310324) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1053947873035026456) (lf 87971467575436) (lf 87971467575436)) (node (lf 532533) (lf 9371900852629469298742) (lf 532533) (lf 532533)) (node (lf 123709958062288) (lf 7453115184498247565320) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309873) (lf 8191327230915257237530) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 972878685991010346) (lf 13221798021)) (node (lf 99517413499013) (lf 8412670146501176623132) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 8486511196778003169364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 7305766411889671651336) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 7969930299621600002122) (lf 1187857)) (node (lf 130303739076749) (lf 8486457131592242069548) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 9371972933313251541088) (lf 6510223439) (lf 6510223439)) (node (lf 2007269) (lf 7674728317161321299980) (lf 2007269) (lf 2007269))) (node (node (lf 30238247673875) (lf 1117019160485757030) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187621) (lf 8634031088580233429044) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 15435874328) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 9371972910223507357750) (lf 12953575607) (lf 12953575607)) (node (lf 15772475619) (lf 8191020976244990836744) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 972878685319921696) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 123154362793995) (lf 7453376415266868084784) (lf 1138699)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 9372026969911710318676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140203907735787) (lf 7969930263337716285448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8855419034664868462636) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 9150666050922397696102) (lf 5704933395) (lf 5704933395)) (node (lf 1144050661371723958) (lf 7674521155976508391444) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 48929945346057) (lf 1053928081825431576) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 8855419039062914973748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 134703329247300) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 882806692101259286) (lf 3326231) (lf 3326231))) (node (node (lf 87045020344130017658339344) (lf 1117021358502264856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 6493974564656153624584) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424597) (lf 7969930276531855818784) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 7305676355290286866468) (lf 155659)) (node (lf 106113677910173) (lf 6641602571436743295004) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389105) (lf 126456722931776) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 7674566185375712411656) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 94567060045848) (lf 7969930285327948841008) (lf 1155211)) (node (lf 1450151) (lf 9371972895929856196636) (lf 1450151) (lf 1450151)) (node (lf 15772278987) (lf 136354072559706) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735727) (lf 5534689831825006821388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252833928) (lf 1116992771199516683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 8634085127377715462188) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1103458883646619656) (lf 14295916691) (lf 14295916691)) (node (lf 25233924184) (lf 6493974571253223391252) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573015638421438472) (lf 864785690750451736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802505322647) (lf 8855446060660679245876) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 1103490773108179006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 1071957876451164182) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7969759143044550311974) (lf 1204363)) (node (lf 3422855203) (lf 98966515908636) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 8634103152771341254720) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 7231871349203642138632) (lf 2040039) (lf 2040039))) (node (node (lf 11611119757) (lf 10470088732) (lf 1071971072872398928) (lf 11611119757)) (node (lf 58826892337187) (lf 8633886968994110799916) (lf 58826892337187) (lf 58826892337187)) (node (lf 129756332376260) (lf 136355146301546) (lf 129756332376260) (lf 129756332376260)) (node (lf 202317723713616) (lf 6051207673089068548108) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 1053958868151468043) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 9372026947921477763116) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109380) (lf 1103512759717183496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204243271902) (lf 7305703368091958116372) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214830107) (lf 1116991671687872536) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 7822284278442500816950) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 1103512765085892696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7305649328194964455450) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7453376409769309945894) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 105563585773596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369543875) (lf 128657088397396) (lf 15369543875) (lf 15369543875)) (node (lf 131407411962027) (lf 7674638242969750470664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 11543830572) (lf 8191291225207982391364) (lf 1695889)) (node (lf 3020251173) (lf 8265006130714777223212) (lf 3020251173) (lf 3020251173)) (node (lf 14027448523) (lf 9371981937213971415130) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 1117012563415990362) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405331) (lf 8412580087702768582708) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 1103496267982045206) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 7969885233938512265236) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 981901273039798296) (lf 2214846487) (lf 2214846487)) (node (lf 368669) (lf 128655075131446) (lf 368669) (lf 368669)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 7305658338692754096160) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3416479) (lf 7969903260431649685546) (lf 581639)) (node (lf 56628540203047) (lf 9371900838335818137628) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399625) (lf 8855464092651374805076) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 954862082686615563) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 119858310889516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 9150639026026098540640) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 8191246158425383026700) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 1144042957273284714) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 1103496269055787046) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 1026940568519524376) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 9150639002936354357302) (lf 140200686117047) (lf 140200686117047)) (node (lf 8634112179769926238370) (lf 6493929528659879837704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 7305793446681575456800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 972878685588357156) (lf 548883)) (node (lf 123705863938193) (lf 94568469331996) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 139650862661696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 116557292929048) (lf 999903583229689918) (lf 1155085)) (node (lf 12416589989) (lf 9371999917527620468764) (lf 12416589989) (lf 12416589989)) (node (lf 129207314768067) (lf 131956428636256) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485263) (lf 6124985642184786214924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 981890280943468608) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1103472077786349576) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 7674566191972782178324) (lf 2007277) (lf 2007277))) (node (node (lf 10404368998033136959498) (lf 1008900880973791256) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 8634103146174271488052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862815) (lf 1103490773510832196) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 7969876227838769135638) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3457383) (lf 882806693175001126) (lf 1597587)) (node (lf 15235063971) (lf 8486313007608072929308) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 8634112159970596012096) (lf 13624729795) (lf 13624729795)) (node (lf 136355549855972) (lf 8191102041038283653128) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647185) (lf 1026906483658555403) (lf 7305793463174249873470) (lf 647185)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 129756332327052) (lf 139654620758136) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194349) (lf 7305586270103599759372) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 100067638165556) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 1103489670241091596) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1148553160883421374) (lf 882806691967041556) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1946329101) (lf 12214255640) (lf 1946329101) (lf 1946329101)) (node (lf 12819194011) (lf 9371810780636921724982) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457250336) (lf 6051162634893771505672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 7305703371390492999706) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 7969930279830390702118) (lf 11074084997)) (node (lf 11611185315) (lf 8486367050803601473564) (lf 11611185315) (lf 11611185315)) (node (lf 6912794691) (lf 8265123246295321624660) (lf 6912794691) (lf 6912794691)) (node (lf 1071986469458493610) (lf 882806691161735176) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 981879282806915083) (lf 8191264204709729747014) (lf 1302663)) (node (lf 3288702989) (lf 8855301941074556616748) (lf 3288702989) (lf 3288702989)) (node (lf 13893198023) (lf 9150666044325327929434) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 1053965467167572064) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 9150449850652492824628) (lf 12148170915) (lf 12148170915)) (node (lf 16644776148) (lf 134702523744288) (lf 16644776148) (lf 16644776148)) (node (lf 3293449) (lf 8191291198819703324692) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1053958868151468056) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 8412697182392592056374) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 828743704423596040) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 7305703374689027883040) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3441023) (lf 891813893100847152) (lf 1630343)) (node (lf 10847144912193109417990) (lf 128653330300956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973254153) (lf 8855473099850629562452) (lf 5973254153) (lf 5973254153)) (node (lf 62129856897071) (lf 7674737322161552801800) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 1008905281637974068) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 128654404042796) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 9150621013826612281444) (lf 16175079633) (lf 16175079633)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 100066162565254) (lf 774704900767711256) (lf 100066162565254) (lf 100066162565254)) (node (lf 1098979476296204436) (lf 131953475846196) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122060489244826) (lf 134702523875376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 6494019608349008805910) (lf 3227925) (lf 3227925))) (node (node (lf 18144022470681) (lf 1053965465221333016) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292319) (lf 116561118134336) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 7674521149379438624776) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 8191237162221244547104) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7674728330355460833316) (lf 1138821)) (node (lf 1008894837821505680) (lf 8486276978811053899804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115221553312) (lf 8855419045659984740416) (lf 106115221553312) (lf 106115221553312)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 136348502523928) (lf 1071964475802632260) (lf 9887652997285959254020)) (node (lf 1515685) (lf 6715425585324827770924) (lf 1515685) (lf 1515685)) (node (lf 14027415693) (lf 128658162139236) (lf 14027415693) (lf 14027415693)) (node (lf 9372026984762366017742) (lf 7010429357724455305228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 8634112148975479734316) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522515988) (lf 134702523547656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640414) (lf 6493992585651732906004) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407060603027) (lf 1144008871808172056) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 1103492972668338246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3457387) (lf 972878685722574886) (lf 872488965)) (node (lf 8338730055520019054755) (lf 9371756723147742019612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 9371999937318829768768) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7305676339897124077576) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 1144000075715018763) (lf 8191327250706466537534) (lf 385055)) (node (lf 11745452195) (lf 8264961094718503436332) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 16174948529) (lf 828747003226963980) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 8633895980591412068404) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 1103478675661520916) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 1071957876316946452) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1008911876090232856) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752076954) (lf 8634031089679745056822) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179297) (lf 828739306377019400) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 7453376403172240179226) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 7305703380186586021930) (lf 13221601413)) (node (lf 15369347237) (lf 9371810766343270563868) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 9150566961834990714964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941739) (lf 972878683709308936) (lf 1941739) (lf 1941739))) (node (node (lf 1695903) (lf 1053936880133685292) (lf 8781587036667273412678) (lf 1695903)) (node (lf 95119232770189) (lf 8043735273822407524396) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8634103170363527299168) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 972878683977744396) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 1080989263955099748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 52232909905995) (lf 1103489671851704356) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7305631311597431685142) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 14630469656) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719620923834398) (lf 8412724203990356328502) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772459235) (lf 7453151213295266594824) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 855785095008075808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 85771235328007) (lf 7305793455477668479024) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 8634058096983858167836) (lf 12282355879) (lf 12282355879)) (node (lf 1477229061658411016) (lf 9150639019429028773972) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 110621361578709332567834670) (lf 7674755336560062316552) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879456909) (lf 1116991671687872523) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8265123224305089069100) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 9372026978707803340900) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 981870486713761816) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 1103496269726875696) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777241) (lf 1117018059967332376) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833775) (lf 8486457142587358347328) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369543845) (lf 7305604282303086018568) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 7969885240535582031904) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 7969903257133114802212) (lf 1138823)) (node (lf 1008911880453062800) (lf 9371720694350722990108) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5570601027) (lf 8634085138372831739968) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 8781388844198808289288) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 810733703893778460) (lf 999907981276201030) (lf 11611021453)) (node (lf 1450121) (lf 8043591158634331406380) (lf 1450121) (lf 1450121)) (node (lf 15906513093) (lf 128658296356966) (lf 15906513093) (lf 15906513093)) (node (lf 9372026984762097385646) (lf 7674512144379207122956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 1008922874092453972) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8855491092258906521644) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 1103492968507588616) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 6494001592850987663380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043492070650799079562) (lf 1026919677798285336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 9371999930721760002100) (lf 16711622839) (lf 16711622839)) (node (lf 1144036915530023070) (lf 1103496271471706186) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309861) (lf 8191327228716233981974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 7969849215037097885734) (lf 1409392645)) (node (lf 55528894275619) (lf 8855256896282189807644) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 119860995244116) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407546245291) (lf 828759097586614280) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 864785695783780396) (lf 8191246189211708604484) (lf 1187979)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8855464095949909688410) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 83418980840614172431630340) (lf 17046683659) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607889) (lf 7822284277342989189172) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967257) (lf 1103496267847827476) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 1080969471201902616) (lf 86321998758028) (lf 86321998758028)) (node (lf 532525) (lf 119858981978166) (lf 532525) (lf 532525)) (node (lf 123709958062240) (lf 7674476113383164837896) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277107) (lf 7305649331493499338784) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3506553) (lf 7305793452179133595690) (lf 1105927)) (node (lf 125906229502117) (lf 8486457122796149047324) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399685) (lf 8634085149367948017748) (lf 5436399685) (lf 5436399685)) (node (lf 16175177901) (lf 7674701293364533772296) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 819754091852234763) (lf 8191291228506517274698) (lf 1140957193)) (node (lf 792728653582860428) (lf 8634031084182186917932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965263) (lf 8634112177562782056544) (lf 7583965263) (lf 7583965263)) (node (lf 2007253) (lf 7969876222341210996748) (lf 2007253) (lf 2007253))) (node (node (lf 30238650343447) (lf 1117019160754192486) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 8855392017465150701620) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 1103478676869480486) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 7231862349700968775702) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 15704342552) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 8634112154473037873206) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 8781316786604770230280) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 999900283084193824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 125353386082315) (lf 7674737344151785357360) (lf 106507)) (node (lf 8486322024707295297670) (lf 8634085118581622439964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 9372062998708729348180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192090831) (lf 8191291192222633558024) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 9372063008604333998182) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 7969669061156398088212) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1080949679992307736) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 9150566944242804670516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 134703463465030) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424537) (lf 891813891356016662) (lf 3424537) (lf 3424537))) (node (node (lf 87046200935750735069642768) (lf 1144042956669141016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362592305) (lf 9371900858127027437632) (lf 4362592305) (lf 4362592305)) (node (lf 56631493189671) (lf 828750301493461000) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 8191327234213792120864) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p33568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a292dc051222d439e03690e6a4b30c448f252578cc21c420fec1fd00ed05a60358168a4ab020408681a30315494e2f18032a4a3045c0b6c06b02d9476607491d8a49f128c388524d8e2219841d0826082df01ac0b7524b81ea492604390f9015146de33282e0a23b0bbc076840106351ebe8db87ae80f716e488e404b809601a403d4457804200bc22b52478d6249162dd84f6a487077c2db821688bb01bc22e5241859a091291fc10309ed48f63bb87cca4771c2c2a85239a26a167291bc65905c51f4633e872c8f5320443e8478d8f1a1ea291ac6cf0e551fc63e987f0a4671d4c3c2c8630f0948c604481e52459441e017801908991d96028910684d7019413540bd8eca02f2917c1050992036a916c1052457132c06d5209802648243ab5229a39a0252193c32701b50ca619480daa44f020c8f047dd8fba1d1a912c7870fbd488e036861708b54886426882a8f7b1ef405e519185e6464290fc10524391fb643287eca43b022c17f80da866f0cdc06d521b8202085a8d8c0bd2362058a248c08d09214866036830101b548460e780812421485e12283bd06354856265859ea33f0ddc8cf521389b2167a908c11106ee4782905d20b0921483e01b8094a41b1d2c3d8520b804a036a3b4c76901794826429873487b71c541ed520780c205e40b1475f8ebe02f28c9c33b0829219e8c9826a909b219c42686c2a3e747cc3d4520380c2480a902c74b0f75480e01d8076a40305e407382ed233d47fe030919aa37b100418f519f80c246f440887a904d20034001919ea37b01843a7877b23791ef63de826e8f9f20ec3e751fd8eee1e228d0c013017a468439947b390221eca8fdc06b03d205aa3f3c7d30fcd1e36408878ca39b473405e47618ec202f28d1c0bd2346062a0fed1e303f947e63a587568553020c15451f78fee1f4c3ae51f58f6647ce408875aa3ab1b942bc87c885b7021c07b82db23a91cf639e87f6a3e347bc4d18b5d026228c28f7d1ef025e04d453051ef939e04dc4be518189f614f48c047418e8220028f6c6e50e0547ae436880790ce201a42cc85b10b11d9e3b380bc8ff7219c3fd51e9842210528f3c4ef0d7146b607a91ac90d321ac4349178a3cb133406d51c981e64722422c0c3019221123d6c8630f591e9642987a4a3c71e543a5c8530e95476603291d8a3c3018c05e91b102cd477e08185bb0439477621484aea3b71ebc8db831ca3b300e403b475590ca1d528c6d18d0639475e879881ea33317b43619199103d475602a80a8a3a721943d747bd8f7a1e928e8c211082d470e03291c2a39f07140d280bd012647363af88630ea5472e07182cd06394726043804b0151471e3358b188e7b02f439e87688ec71d8c05e47e190a61f828e2c7a910221f928e1c22904d547062108452a37f013488b51bd80ee00040b051bb81220c6c8dcc755236f21943dc51b5811a46ce26380da8eef214c3bb51b18eee1ef642987628e771cec3de51af8ce22a928d6c087036e21123b9c8630ee546ae031803b01ce05e48cdc077231702f48c587468f1720ec3c547a1a3361e828d4c1cd02c1469e43187a08f0f21943c351a589a2167a3eec8630fb9468e3c391a190ca1d820b4c11702d11de63bc883b0f4d467e0b08077233b1dcc8cdc8630e8d1db6432876ca33321ac4255127811a449a8cbc73b0f514656436883390ce20ca8c9c7a9017a1cec3b35191845209a28c7c31b231b02f43db918b90c61d7a422c05301511cfe39f8844a313119c303407b81e601ea8c3c6e50e8a1c628c2c4db094d43de37290f6a2971a0c39447c98a7e13848a547438e861f228c1c4e10b55460628b917f90021c143a0c74110bd1d163a28868a2fb0274257517b8dce1c028bcc6e50e351f0643387c0a2ef1b848bb47458e8a2154382517786960daa8bac6f50db60e7438651738dca1c128b8c7fd0a2d45be376871a8f8b21ac3e2516d8a6a1c12427c84f0d8545ae27986b88ffb216c3fe51698de21ca28b3c58d22b91e063a08780a2cb1fe4402c86b1009458e402886b10a94586361880910b6213a8afc3b5076e0d5c15e515d867e0cac06d515b8d5e1c428acc09d041e06f28abc23506160af28aac20d013a06f28a9c6c70e21454618382bca29f195c24684a6a29b1c5c353886910d620fa8a5c701229316ac8a3c85910b620628a2cedf059a41ea8a1c3b507724506045822b06120af289fc3e3076944f604684cf085e124289dc6e107420da289cc7a110c61eda89bc0c3018e165a89ac0c701ae085a22ac06f08a944ce3f1913190761de2897c457225b183430a86d8a2570d341b4422f819a034c019422d845a08bc36c512980de133c22a512789a21242892c70b0aa5448e07d81db0429448626c80daa23f0474286511d8996446e0ef8596a23312cc27345af8af216ba88bc0fb222b01a403d421f822e054a10cc21f01860862889c6db0de21c32888c5b9221f132c27b510d8de21bdc317510b860a1a7a2ccc06f084e115a2cac59901ae1652884c1df0b72132c2cd510780d203fc03d510589921152881c6e90a861c12880c6c90e2143fe38185ed21fb215c410c867104143ee36490f98cca1c4287bc7030e3243d642a90f390d621a2878c6e90e0943be5fd83bf15c143b61e083c7159d43ae52983bf143543a628285070065439e118830704fd) (ReplayFast.packedGroup 6 0x195c32651fd8216044474451b180c646c20c5c1cd031647f40b1520da41a0aa29b1c2c526c308a4154535f80ba00ca9aec5df0df61b629adc0c7018a1c9434e5359866619949abc09f05c51ebe175831b0f5e0aa29aac6610bf10aae175822505820aaa8dcc2cd012a46e418e53538d4a0c7a9a8c1e1023e05c2997c4cf265d4d3e37a83990e194d3631b934b87964d2615283b2a68f2034439880b104a19ac31a86bb0e2d4d161ee8353076515fe2bf86750e2d4d0e05381c0a683105c93f85c4a67f17242f651998b92466299ec3a506d54cee129836882b71b948c0415582b600640aa53398cd61c6299bc30907f54cd62818526a6671b6c94353318ca61c42997c42f08b94cb636d90f8a65717ac994c7eb10694c9e36a85f8a64b15e42d653238a0614a2990c34d07714c7e37f862ea63b1fec41085eb0d7e145298dc5030a594c6636e8710a62f097c1b65315869a0db2975c0a725d54c4e412863aa62315d48bc530f889217e2986c6e10e214c2e15a83b8a61319ac31c53078bae192a982c3b526071b2c38853018422104a97fc48d0ad94bf60cc856ea28f451c38245618af2158297dc081010a4adc27d9171a2e2202297cc6590e214bde19d8416a5eb215c38252f38dba495a978c14b0a594bbe2ed85d900654bb629a85170a2a04a421d92eb838212bc0f684db0b654ba6281856c866f02140418638864b0c9419b52e78d0e1a1406d92e309ea1702972c68701b54b8e107820901b54b860a6836ca5bf096c1b452dd856a193296dc2b507654b661a683b2a5af0cd435c52d584560af2969c3a122554b46042808325754b3e31d92cd8e024b2e42c8834a5930cb420852c7833215bc39183b4a58b1b1438852c390b21c12960c3e30e514afe26592bd89ea036a95dc5cb0c754ae6269869aa56f13ec2b147e580ca1f943f091970ec6002413552b5810a12fc3af52b3810e03d406d52b1a2aa036c04381bca443488430451dda3ba1242945c10325154abe0ef8103245544ce031883d2266059a956c1ad01214aae2ee864a87ab1d9c3d483d4a553038c0218864a54f41ec840846f20ed41ee231846920f54a96044858d0b12036c010819ea4db199425641fd880207240fe526b83a60ddc0b052538caa49b28edc2c1044a476a0a0c76f0f361cd49358140a1bf079c0b550cf8bca494a865c4cb0b39186e30d84b70982432a30dd0df096a433a30cc6190c361b62951c6df0e21468e1818340886710cc21886d885eb020c17a91a2a24706fc89152a18d0a1c9a94fc35f02751e8611192030f4209a294ec34b06d14a6e25b875ea533109c882529780d6079c06d52958cae1942949c653252319f432746b58d6a1c42947c0df251b00dc03b528b8b72086a944c11103154a1e32e8710a50b16ec89252838cbe0b92940c3e101b549fe18181eb245949f60f59120a4f719fc06d525983ce01ac92c527982d649de0178454a4eb07fc939c0930eaa1e4a938c42d0899484626c9210a2430c44890526f89aa116a936c5d70ca149ae21f824aa4d31dbc3ab52678ca61942932c11702d5498e92584f6a3c7478c0ff5261884e497e26a8454a4231c94908473782c644c439b524b8d661c42917c42708a948a636d8710a4230c4434f520f83ce05ba16ec2dd0e21481e2528710809f013c88a5201899211720b4c1e702d1476e17591db0555473e32b8710a3831c9418883faa37b17dc22651bb8e9601da8d5c5f7225f109c226442d885a10ac36c50ed85da43ae0718041059a219a435c053036e492a1c8c7a323a60ab21c4c3890da20e42433c07f2375219603f922890c7019443347bd80ca1ef242dc0e1239d214e037912e90a3013488a484f838e46aa425c2ef2379211e17c9210907b12f48e0483b80de48ba41bc1c7240d20c60e39200905f01fc907407780c201da0c5c081031509a60328268812b01fc04a409780fe025a155c08305550636040818c831f02040c7409180fe024223ec08508f9114e033845284db0194136427180ca09c2137c06504dd059e031816682c7018c0b1416580c605920b0c06302c111ee042847a88ff021423f409380fe024a156c083055912060428480905b43b4875482390b6213a40ec85b10591dfe42d877e8fd7216c411473590a61cd23cdc8530f351dbe429876e8ebf218c3af473190c61cc23ebc8630fd51f563eb87d48f871f5c3e147838fae1e0a40dc81d1035203640e880c900320744004825908e20da409c847105d1fa642387e89023211c412473990d61ce2407c86b10611f4e3e988128fef1f4c3fb47cb902220f23cfc8110f3d0f2641d83c8869320ec1a447bf9076203a3cbc83b0f2d1cce43287328f3321943cc46c390a21b0a39cc84b0d850f263e583c886931efc1a440138e72004a39bc73700251cd639a80128e671ccc00947318e62004a0fec0e700c207f292ec1cf05ea0f528c8c065232146a60888063235149560e29254a447132491151578116455a8a8c08b22a144160379104a223040c888436d8dc20db213fc06d04fd0af604582bc8a531b7c294417180d605c2054c087015105ae035816a8bf31b742fc452f8dbe14ba295c6df0a55149e36f85268a5b1b7c296436b8dc20daa1b7c6e106dd0da637083688e1b1b6c386419f8112067a22cc06f08b1116e037845aa2571b848955129885e)) (q (ReplayFast.packedGroup 6 0x1b742268d3aa90f2254a4551bd804a00548de5269a6d2024a7d2c1ad24d13ae675c8fa503523afa75cc1ad03463ae2a3cd48708da11c4a3c84e1112a01bc2a88d9b12af1c449798956a92305e47f3496180de01ac7ab81751e19255e32e896112d2255c2e594130e0d523e3728716a91b12343255487912a521ca45c53f12755226036806f00d238a417d82f91cea1c9472e548780de51e4034947d1ce1521633280a7095d51e62709479126d520e204821ca90318bc14e82970bf6390470b8223289151fe2928552a8f3117c233846500d251e4734947d912a1542a3dc42108f54efe0e693bea8f3009400a94770c521132a3bc65d254551d612085f0a8e7033c060821d1ded49a60499269027951c6034807f010a36dc24d8e52a8df427c7284905920a24024b0c65d0cae2582a36c5c90bd551ae2368f8aa8d301a4727546780de519c233846d1e79519e03780691baa117c6e94ef780d601a477b5465829a51861a6836a912b225449584e10c5a24da482c4e1120905760af815d2341427e233846d2121424e901874704ce1d7a7e0c06f00da01a423284711c5122568499461213e034c06780c100de01b40358069043a0a7414b86270c5a13dca318e7d1f36413c86990211ffa421c0bc82ed10ea2254228884e9ecb3d9470e81791f81518e4488541125551861d3909ea8bf05f4448509fa12601a4a2f8e592126517c03790a908d2427aa2fc0d3019e1c34378859c9e13395c0bd8de89def3bdc7848dcf00d601a40b98de89e1301ac77b80691bfd3bde784817902fe3bda784cf0902ea3d4aa2ec2710ef2059a7c0c1751f013f7e0bc8fdea8b7034c060865d09ed516606080d324c5515e1d3821c911b223438850938e16424a446c015004619843328260911322341de8888a8ab05e40bf8efca82b0f8c20a488fa82a223aa27c06d00d60fc41a98392a127513c06980c100de01ac034862d09ee3e0484d8e55112205d479985252125514e037806b00d23dfc72881791fb54c9e331825f264e0da2a27c025002a18b4315844d01a6030427b944ea8a3424c72a544f80d23954037944da136424e231909282cb46740b2544b85da1f92a24c2ed10c5511e36986d7046d51161a983b4a88707840b55441844650fe17d826aa87b149c0ab543b845e1172a1cc4d708b950de06380c50e4a1a82a1ac6f90e5150ce17880e30ec550c615f82c5057a38e2a17c559031d0f6e0eb82fd07b547d617591f4a85b07340888166a857018c0ea8766a85303d40d980a8a84f10dc36c542585e609c272fc7130e4a397c20083d6a8471b8487c5421842613c42e0427d8dd21b8c5e4827d190a16241f8872a84fb1ba45e483f104f9507e2788939a5c6170213ec6e30dd21b9c6508bc90e561ca42c7858d0d2a1a241a98555127224dc13e83b2a83b2094405427d81b613c413e82bd013e1994a0d427d805a09f4a0b541ba3ba12aaa0cc39b0825505e0b5839294bb505ca0c8979026a2972a0cc12f026e272aa0bc99f145a04c45ac488f910a223c09b8888a82b505444f813511495056098812f11c9504e42b88210bd51a0e34194118dee1c9a1cfc6f5073e1c322f7c4410a3a1ffc40188110f8617bc360c6c106c1503e220940d8b9617aaa05c6f907ce1caaa04c1dd26cd4d1e2bc93470d7e1af4a03c635232a1c5a9a3c579268e4ff2a02c5332807110498e45118d7e14442f75401891a12b2995c66b0b964cac31a53ff86a2051c1b653fd8af215729fdc6690b9e18d29fcc665014e0b8a850c411062a1aa284bd0971cb6118c85053f79c4a40bc9fac46320614fce81290330c6640ea421c7eb10854fc6043808b0cc6097c172514b8dee452a9f7c1290a2d4fb68798718a7d302340459253010e00ac00b865727d14a463299290a7d7200428a4f019e123c040d28e94a7cb19749f253e9889a12b29f3c6670e514f3e043808b066a4f3a9efc08701124f7a9f2c08d010e13bc25553e38b9617b29f0c08d011216242b853df842206f29eec6e923014f6e29b93d989f6145a9eac08d01124f529ebc087011206f29eac5030ae54f4e2ba855ea7a3182c36c53cf8cbe0b8a3a1c08b010e1d0a948c08d01164a423a1c32d05c50df6374837d0e0a1d0c43053cd8af2157a9e5c579279319ac85653c78cfa1ae2119c233046a1b629e2c6d9046a0ee29e1c08305d61d9a398c06504461cc29e0c4bf0842180c22953bf822246c29dec085097a1d7a9ddc2f903ae1d8a9dcc0e301da36b29dbc22304894ed69da85a30b523fba9dad0c90b4e3fb29d9c6eb0e314ec608093af83ba036a9d6c4990e214eae08093a983be036a9d3d09508da42929d2cf3308da3cba9d1c4d708b54e86206840920e52c3e1df8b0ea73f2c541df8c2ca73b30c41df8b1aa73730e49ccc3bf164921a64348854a72f13ec2af53958be24e4e87e8702a7232ca41df8c3ca70b4e1460c538f98360efc580538d95c60efc5fe538b8b9617ba9c4d36701b602241dc538797f20efc56f5385877e2bfa9c1d2cb0c6d4e06354937f8e7e21729bec8570ff6145a9bdc7fd10694de6750817d1d0d4dde0ba81811ef14dd608180f51d3d4dce16082a8a6e300dc049536f8ab211ea8fac2c523e94db602c8156a3eb02448fa82a8a6d718cc23e5289839a4a228dcc04123714da68dd8756a6cf022c18480daa6cb) (ReplayFast.packedGroup 6 0x16e403580691c420a5c71a8e391be2382470e8e69038e012414e8e4901da38bc388445185da088c1668865012a11443ab87a504d538be03680691c5a0bb40378e7101a2017c01184950cca195c2518e79057a370425d8e2e9c73240400781151c4238d414b85b901a201bc0358069004638e46f68e0302f60a7472187110cca195c25182bd1b7624f44434e398b7201ac03484611bd638040e3829d1c8203b4388806900da389c1768e1701a2017c01184950cca195c2518e65057a36e425d893d0082219271ac06f00d2348c68e84611a3538be49e88649c43127c6eec8790e213736036806905da0bac710493d858a0b347084933926e242c18b88c690f3009400a86df0dba113208ac06900de39cc74184611cd6119473f8d251031003e480800f00d2373408a85b50b763964705806910f20a74725487980d601a46f981c701da01a469283791cd61c44034806d1c5e0bb40378e7301a2017c01184950cca195c2518e7b057a370c25d8e3d008617f6162886486f314942fe41159b9a003c0348025002a04541bc8e7f08be37747354379801e24046e681150b6e0de422f8069004a005443c89331bba393a43cc06d00d2009400a8ddd1c4d17f62fe8878926701ac03484750bfa37ac70081c701de1c2c47ec4b500d223f471a80830cc21974a4048fd81a201a401188fd057a194c32a86432902021473248fd8cc6197c16c948100fe36e22fec5251e81107e01080150dc2107a23ad30d004200549518156883f1b7c0ab43799b9a01a469087111b9a01a472a80d10046199432b82bd053a0a5c71c8e471c36057616088c6822b373403780691cde3734034806f1ca21c2c49d81151b9a01a40378e510e16240473985b71c0603bc007806d1c5201ac6f6853101a6033c02f88fd06e20de41ba83770e02397442b885d0fd211d42cf887b1122522439287231cea12e42fe884d083e24cc1b38e190092088c0ae493387c60ea22fec06f00da171c2fe861f126523f649e88fd1dff1be4a27493d81a6033c2cf41159b9a01a40378e510e16240473985b71c0603bc0358ded038e01b4714805f0b123bfc49d893d0dca47b442b885521e61c6c38b82f906ee12e48f08763001a044c08a87a5109a17f41384f49853a390a77fc06f00d202140408e6d0ad237da6e6c90100de01ac77f846d08c63d2486a8f950b6e37347fa4f4980de01ac2da85bb1f3237347fc4eff801e3bfc4804f41804a0054330844c9e773f9c2338fea9bbb14946ee4eff9dfe2242788c025002a3c4277fc025002a3bfc2928f11a5e6113277fc06f00d63bfc23390bf1f1616dca484eff9dfe431c7c685b702f23faa77fc5b50b763e440bc8fee9bf3033c060806f042e08740d081b707fa43b47724ddd889a198443c48ef91560f144774dd780de01b48258fc12091371e80e84712035003e6eb800f00de01a46ea8dc71e8a3cc4a338d3d00d63bec0368f230166033c060889302f23c3414b829d042e087478c8f2703420ff48768711094a3a6a6ebc00f00de01a46ea8dc71e8a11c4034806f1baa01ac77d8f491e8e16dc6e68f0c9b8f01a4037800f1baa3d240358efb120216d4a2f8f46920302cc495400f801e118c0598dc7120234eca2c490188ce033c060806d00d63bf47998f25112605e4787821d08120e6c79d83771201371e007846308d2119c0358dc71bae3d342db8f0f28aa22426ebc06b0b6a16e477f8f111b9b05e44484dc79a763d3c7a08819893e1c42302d19d106d003e0348ddd001e2254a3185511bb5003e034806b1b8a373c6fc8dc7038e45246ed85b51bb212d4077870b001d17fe03f80851b52126c6eb442580d201b46e582ed08470a746e6400f80d201b46e5806b1b8a017c43d893b0846109417c83770ec647843f0800f0226045422986050bfe512a212c0691032377a211c60305f61d8c3f08453001e109421191e106f20dd4a25c7010e7221528a4c17b112137e62db85b91ba3376c2328dd89033374487b8725127902ce03485a128f245240598dd928b601a46848710816720642d08895229251e40378069016639bca2d947d1ce120662d0948681672254a45881928f2452405980d3018201a46fc84f7289537e60348df928970a5c70d4819912a452403485511cad1dfea2584528167452444a94790166522c2d888190efe061c42c8707112d51f695185529cef0b3443240b381a603048a480b31cbf13dc6fcd45b10f21b7c9254879804200549868156816751e444a80690166522c73e40b380d251e473f8e55112a14c4a3f8e670836012443c80b3053a391a059c06b00d237bc0e3806d1c56088c07680b30f9d21e6034807f010221d46df8df903ee06d443c47cf85da017c3b0876728921ccc8cb86050bfe044c08a82690e72057442a8701112d02ce03680691c560bb40358def038e034c067805f0166130c22884bb1d0209ac73b87a30f4e1ccc3e781111bf215a472f859aa29351f48a4485b8102216a76ec0cf018201b47f59043292a085c20681b720f20ff40d090ed1db94526a3c949708d24524a4c549b85f2467a7fec06d209e0bb40358f9b019e03040bc8ffd042e08740d081b707fa43ac7755499912a24eaa4bc895291651e406980c100de434c6cd92629e370a5c78d5495819e030410e5493853a3caa8a4d1490e0d34ee01280150dbe))) (q (q (ReplayFast.packedGroup 6 0x3c5c3ee81792406424c0b247e181be00dc03f806d00be1f840bc800100ee3c543a482cd0eaa02523f0c06d00be3c142288f028fbb017c7838f291e2e05e441e87dd2405138e2718f2a8bff01ac77e84a10b763a1c77781cb0bfe0a7477a45ff80d601a46e280df006e01b4779805f08a20a5c77844258846003c4ab84c1125621e408a853100da01ac212870b28b23bf479281d50bfe3a7c24d8f4b08420a74795808504cb0bb4074805f00021d8c03987e10f9e114c006826523c117fe43c94592926138e06f803700da3c9402f84511e351096034887910323762211c00f12ae1304495811508ce37e422484230b424492211c0690bfe17dc6e4842500d637140ea805f09c61cf407884228e7b1cf427344e389c601a40368dcb044610940358dc503aa017c3b487d30b06218c38986a301a6034403485fb0cda1a7c6ef4df992ae119c4958069084a0454385800f00d637140ea806d1b9613046fc86a309c618bc2fd82970fca372422982230016218a6fcc879250e24da4abc92b10f210ec08a8531001e01bc7108df91e8a1c2c71784e112ad38be03780691baa3b7c385806b1df6075425b80eb00da3c8c02f8e2f0ec61da43cd87a50fee3c3427386a30c5e17ec14b826b04463c62786c5e90bee3c6401d82230496213c134835b1e1a0dc41bb83a908123ce276fc06d00de3c8c176829d1e4d38be037807f010a3a6c24d8f429bf30de408a4ddb8cda181a3a0c7410e0d374633683cf276524ae43c8819022a01bc0348f110a4a373c79884671e65224e4498e5108de4242449c46908c2393a443c463212921f62d38892822b003c2ba806d00d601a48598ddb1c5e374443e8887098224ac7248e7d1be238b407882ed10f60a5ca158e1d232e088c13483771cc216f406780c129060452495c5750b7a518a443c06f00d215d47378e710b4616f4495487d9c5e01bc0358edf110e01bc6eb857500d6434c8408f97096e0bb414b8dc70b7a37e47fb85a710fa213a76fce2f0aea01b4035846908ce413c7cd9087052e3d3481085bd1ff9376e0358ddb1fde118c2348fc11dbe20647c74edf801e3fbc8598ddb1e8e118c234906103aa11a42318fc100be388483d80e91e9a01cc14b9019249e114476f506180da38848224fef9bb601bc0368fef209611bc71090409fdf376c037806b1fde35147cb846f10323e2a7f7d0b31bb601bc7f792a71ae620627f7c00f03aa376c068806f00be008c176889102fa366c388849f217a493c24a926d1dca433432b84bd057a4aa416290649e9b130402f81d510f6000607482ed0ebe46c43a3800100ed3d1e7f78ddb80de01a483090b301a201a400a80231bb6348c724924b1c6a199432b84a31266231c15e8f471b8138d60348d230e21376e6ed90b31c6a107c9254e3581a201bc0348015004638d468e8e430e22199432b84a3118e24cc15e8f471b7538d603484611c4238d4720806901a2005401187110cca195c25188c712660af46dc8f47a49a24f26edc06f00d237546848ddb08c220646e94dd180de37447a68f4708e23d127a6c46908ce3d326e8c06f00d237446ea50b380de01a414e8e2f1fde41867288e571a2e118440c8e4e9fdf01bc0358fef213a517c7bf4fef9c5e118c2348fc110324252717c06f1c5e3fbc2348ff988ce42927f7d09d1fdb11c484d49019b3611bc6c745fd9b3211b46c7411580d2382473e85a7125502ce3328340801f003c08a80b308ce11a42fe8901053a4292480c46308d23f0440c829d212917f608a80b31202003c2fe4fbb8452218a2fec46308d23f042fe8fba9f8321e46c945fd88d2118c068806d00d6017c0118711093e43247c7904520f616e424a80e905da3fb486181c70cca195c25184bb057a3b7c2fe90609f7711a423184671b46431485290870e220a5c8108665094a3a0c77540b3801e0454037806b01663eec443c46f08e242ec84d8f951b320a5c0be901b0e220a7483f8665094a221c1668ee29f7701bc84e90d31b3611b485e8297203a1c4414e90810cca12947418ee49b3b0bcc8e140b3822a003c035806f1f823e5c4808d9d0b723fdc0bc80e7213a02cc71090bd007a01dc035806f1f2e16e47fb81c702f2039c036904b01a2033c060805f0e8e1d343cb81ff040606841fe829d21020bb4418840106e242cc1fd91c1254a436c7dd92b5034a433424b8ee49f83240400781151b3a16e47e0945311213f0608a846f1202003c6ce85b9016601bc7108fe71f820a749534fc180de01ac7c581c702f2039c6c7806d208220c41b88377215e3f041fe82030e221e54251874b251a3b6a7e0c06f00da41041768d8f01a2033c02f80232382430438884950cca195c25190b9057a3b6c25f905f0bfb00dc2fe4e7b81d201bc03690051d9200ec1669369105d367603790d91b3a11bc23890bf1032435208ac00f00de01a408a8e2f1cf639c4737846b1cc601a403782971c323474388829d1c8612943328e831b7539ee71780691cf6348c73e845f1cd20a5c70e8711053a392425286651b823a0e16688c69cf738bc034846508c239ec733486990d247b273dc0691a4203440118711053a391c25286650cae231ca188dbe9c5f01bc0348e511cae119472a41159202003c08a806b00d216e47178de91cae45246ff4e3d8f321ee271cc65f0e2138be480800f022a) (ReplayFast.packedGroup 6 0x5dc448473d807e06a409e444f835a49d20b2c03f01c23e9208ac6d30a5901ce034806f001e3944034806f00d637b406780c128c639c42a8889500e639bc08a94571c0504560b9887c80e701bc0348d1d28b1003e08a800f2476034c00780c102ca13dc03980691a2e492a0b2c07302ca01bc034844f1ca2393c22f8e548bff01bc03484759c02381c22f8e02889f0454007923a85b3117c715415d9c82117c723400f80e6059408a800f01a201bc035806900be008c2d082d902ba113c2ff84751cc6380c6f68dd50b761c440ea8e6f10d612dc6dd807f0086039414e8e4305da1cf443286a5057e0b1473a8e370c7e0af223ac5ff00d601a423a8dd31bd638040ea85bb0e22399c435870b1b72039447e447580d211d42dd87cf053a37f23e7c4750b761c2c2ff86af8e220bb40348423098215d402f84a306f212549dc85fb1c0a1f9441e44758836117c26085ff0b42034c068806900be1f3c4408e0703aa1c444358dbf053a391c23a87e70fa6114c2c185fb0c061c4c74086af0d3d11d603f82ed01c61da2227c15d00e6059408a806f00d239447278dff08be16ec72a415d85b216840398165001e01bc03481cb02ba345c7288e4f0982117c20d8e55089e11d49278db688eb1d74034805f00fe0384021876905f20bcc7268e33012606941d78df4889f01a40378e510982034c06887e70fa6114c2c185fb0c061c4c23a8e5a82bb0b640398165001e17fc0ae806f00d2398c4958dbb008603840e581ed0aea113c2e0492b83da15d4446d24f0b81220e9278dba889f1c44068806f00d2017c01186650cae125415e8e6d1c6e12f41798865058a0b24721828f1c310576007857503da01cc44185c101a201a40118297053a199432b84a3057a113c6da8db302ba36ba3eec2ed0fb9220e03985ff0e21220603580691bd6117c6f747cf80d2519c6ec45ff80d2008400a86e10dbe055c684444f822a1c2c070807f022a059403982d9001e072c22884c10a6201a42ff8297053a385c72082230082512422787ce8bff003c03982d9052e038403f81cb098207b42ba80d100d2008c14e85ff1a2a384c111871106f2199432b85fb057a218c3eec2f31c6117fe20d845f01c201fc26081cb03da16842ba80d301a201a402f82ed0ed21f9c3e984530b0617ec301871306f20b9c46382cd1c36387c23ac6b10d3d0de638785c124960de2228c06b00d2017c6f58dab0086038414b829d1bc611446f342d980e6059408a800f00de01b403580691c5238946f28e270982075422f8e2b0b7637ec034806d1a22034402f80230e220a5c14e86650cae128c7078e23057a36c402480ed1b9a39da039c11500de01b4035807305b211b423a90311e463dac8248d650fba16ec7e381790e220a5c14e84a31cf640aa23ac0730bfe01bc23a8d3d0e2117f62fe871090ff0ddc41847e182f2186e8f180768bff01cc30d85ff0452088c068806f00460a5c3328657057a401a30dc2d9007a11b40398165022a003c068806f00d6017c011944d1efe125423b81d52132514c7ed86650cae021425e80e7057a416c179919a8bff045438582d9007a01cc298800f01a201bc0358023052e0a742ff861b0d66125433286610cae128c15e862f083e17ec3f08f751f9e415c83e81d501ce0bcc25e88628fc301bc03580e905da09ac3d191a7232e1d543a380770fc23d842718eae8fc350ac0bc84bd1fe5186e2ba85c10aa117fe16c846d00e604540378477203641fc16c846d00d601cc037811508ee3e5401e8531001e15d407482ed0cba0de42fd862104d61e8c8cb8755083e50ac25e861b093a3b8c271c2cd012911de2dd945a883f220c43f870710ae195c41992d111010de6330862e85b301cc0b28115001e01bc036806b21223cf46c78f8b208207541bc90bb01d612dc385923b083e3f9c3888477053a197483b82ed05b209a413583770bf642bc31784090cc624ca23bc06f00da4104111829720290b66037806d20820bb402f87a5232e1d8c9e1807f20be3b6c16c91ac883f15d40f685c086f30594039837928b601bc6c7871086f30594039806f00d63e2c08a85bb1fce05e426d90910a6211cc38587e9112e099642e870680e7059408a806f00d6118c233889109c601cca2684771ef901ce448807508ce118c00784c102ca0454298806d00d601cc7c6904303aa1c2c43d8297053a0de2039c4e31122118c0b2811500d616ec0398ef902f23c2a039c11509c616ec448807500e6118c0b2800f083e17fc388811508c6059427185bb112205e4385806d1f8a003c0ea84c10a6212547f4808508420a741328fcc8bff01b4035805f1ed23d540e5847509463ab414b829d1ebe11447b944e39122119c231816500d617fc27187e102f21f747c647e1883e1f7476e901706ce22323eec0d30182397a2ffc06f289a35f4a2c44e39a76516479f4379a02e41e4111837888ef05e42dd8fd886f30994227944882cb04541bc8164884701ac03481cb03aa37820b2c1151256108c21d85310e160594212c4770fd22174383893a82cb0454495870b001e255c21184250bfe0754260853100da0a740b284e30942126c7928f2b1e960214210826489c701b402f8e9f1d1e3a4c24985bb1d3a3a2c04281790001059626085ff03aa0a74036805f00fe037c27184930b760a5c3f08f1f1e0e)) (q (ReplayFast.packedGroup 6 0xbb4875809107fa1d5c3cd87a5276e09a41ad83710751092e43c9206840b01ac037806d1ed60a5c7b0822305da1c2c43c80cf01821024239821506e2068413487a30eaa02440b0d2071d5d02461668090825b01cc00780b7053a01bc08782970e1614c401c812900d6081407580770e8e1dcc125812d1eea042c93593a120e6525423985b706e2420c0ea8160849701bc14b870b053a00e4094806d00d63dac815810b00d601bc0368f6b01d621d402f80770e8e1dcc125903d05de074c3af84b31cf6126c823424b80d601bc0368f6b081211cca4a83710b6e05840ea904c825b03ac44b8875007204a4037806b05da47643a387490e9e1dcc8d387990e760a5c21e83710dd21c0442e881308e611dc111826b025a3e2408587310ba2181c9a986a5077e0c72096d1a705da088c135887500de01ac02f8377079a181c2e885c90e620924125810d059a04b47a88eaf036622121e6d35309720f343af447780de01ac7b09011021649aa239c409262a0ea221ec88b07360e5c444420580e602dc037810f10f207c438588970a6210ec14e806d209241fc23982ed01d21fa442e82970e02406c37487a0821f02dc039800f021e08141bec17511210de61d4829706d90816037806b28d63e52087c29d00de04a408781f1254e081429783790d66199449982110742223a1bcc06f021e1c42102c06f021e51620f8c4770e21043e36f9285120102ce06880c10cba02ca05bc06f016e3f6c087829d1f9d043e007806f00d602dc7ab810b00da3f1c7ed812900e625848ec82ed0e8e1eb43b9926b1fc6043c0f88ebf1d720ebc9b18fca83e3003c03980b700de3f6c08781a1025225840368fc723b21d3c39d82ed01d2030400a80a9057e0f0418d410f80de01ac7ab810b025225840368fc723b21d1c3b9926b1fc61d243cc876d0eaa03a401c813d0a1e043c7fa81f11fce10f40498ebf052e3efc3988085092e3fca0f8c06f0942024c75f410f80da01bc7e380e90182009400a84db08da3cec8de844d1f7e17a4111809304923afc15f82c101523f2c1d781ba816f003c039803900de01b403580e702fe0de40f884dd0bfa02dc05c81c703923dfc7b58f951eea11b423887e123b23e2c7cb87470e921d343a8870b234e1db43cc87970fee081430d850f027a0034087826906fa225a30dc06b00de01b47b58025002a46f42268f610bd2088c2738317049117f6039800f02fe01bc036806b0bfa41247ca907f021622522fec073001e05fc07380390fc2186a26ec1f100e6039c007803900de01ac2fe87e1053a13747bf47e18b4221ea2fec37900de0a7484d42db8a1e152a0f8c37900e6003c0bf80e7018201bc036806b002a06840d681a303e241247ca8ee31f72071c05482bf0bfa0b6c169901b20c6480c11182f3241917f6035806f1f2a01b4824907f10fa47648cf874721621eb41d7936120c507c600781ad034201cc0bf80e700de0304036806b00be005423687e10bfa3dfc7b58eaf1f1602a424d82bf053a3e4c7ba887d010a12cc8ec87470e9e1d7c39d81f1063517f60d0800f00e611b43f081ad00de030403680150bfa40c4764904101520a7424d84a52056411c04284b3115621ac1d79005207a0bbc42748ab853a0a5c17045fd801e042c0d08073035a05fc03785fd1daa0a7476888958c0a47622fec37900e62254060801501521994037849b0bf922560608015015219946ee84a690fb01bc17682f905e641cc1d790568fc3068c0bf80e700de01b4035805f1d723eac7d88f511f6a071c24d8fb7053a02142598faf23b20bb48c544dd838e1f8220fc87b11550de620f81c700d601bc6a28073001e05fc09484dd0e220de425181c111091376035806f1a8a516220fc073001e05fc0738039083e516c26e887d0e21220e8fc91d890fb04a4037806b0dba21e46a28d8f1a62070408581ad1f4a110445644dda8b601bc25087110dbe1b6c6c7846f0a92366a20fc073001e05fc0738039083e46ec3ca441f8b4201cc007817f01ce07fc1bcc06f001e01cc26e81ad00d63abc085806d1d923b540bf80e7007221f424f8edb08de3b942da870b06f2125414b86211dc201dc761841f083a1cc43a3487d80de34c438844dd8346068403780cf0042128426e819f10fa363c927487d892e01bc237924f0d92366c2da856c89bb01bc6a5924e80e701bc034800f00d634747288ded021613747018173038e058c3bb879500e621f4737889501c2220a44ac5a100d201bc0358ded038e05cc68e81ff035a220a43ec5a100d201bc0358ded038e042c0b981630eee1e5468e80c1002a03bc0ff81a1035a49246dd487b8b4e51e226fc1ad09bd21ae060801505ae02a22c1c08304521cca26fc0e101251376037806910d639c40358ded021634742c184dd28b239ba26ed49500d201bc0358ded081239740e9806d1c52103472182ed06ee21f407884dd23c2211c03f8df7036636ea26ec06900de347426e84df250e25422c1c06900de01ac6f6810b10d639c443e85a1042216ec2db8e6f1ce621ec7a4806900de01ac6f681d5096e01b471480d1019e017c17680f123c21da41b883770fa639742c1871307f521f6036806f00d238a40358ded019e03049218215042e39cc20684090b7607547218e5d1cde0bb40788377096e21ec8f0486b80d201bc0358ded0f9f) (q (ReplayFast.packedGroup 6 0x504c38140158c0650fa007c00f00be0054059846900d6119c7cd84631f1e127c6a48710816701ac0348d0b1be211942308def103237aa007c06b00d2017c0598015019e0304036815d001e08146858de51bc207c4a4a8217025a0ff420681a11bce0a5c6f1871121da12946d5420588c60b6406980c124c6118c18c846305b2034c060926308ce01ac06780c100da3db47ac8eb1052e525410b829d1ec60ff40d090ed1eed003e0ae806b00be02cc00a800f00da081401c846308ce05fc16c837d28b23db4758829d09be220c7bb437d88c60b6406980c124c6118c18cc2d906310816007805f00d601a41be8dab035a07b40ae81290382107c1028dee86fb01a402f806b1a1600540ae82050633481c096420580d201ac685945882bb017c00a800f02ba081423182d9007216d42dd85a100d61c44927849f1eaa3e4475680e702fe072c22742d980d621e46a1420582ba01ac034805f0166005468587110b7616d403580691be6108c6f0806d1bca127c251845082bb01ac034805f01660054096815d053a379c10284a50cca0a5c6d58e831bc5081602f80151bba04b20aec01500be04b4059800f0072119c385806b00da3db443c82971ec6088c14e8f7701d20bb4388865d0be618bc25285fb1d6209ac8f984e2825b01ac440846308ce3e3202fc00f06fa003c0948015016604b402f889102e648ec38580d300d200942a786df0a5a140c16c85ff0b6e081422f84b51cd60754388815d0cae10842488e64840b16dc0348e7f1cce0754260841b02bb081403487110cba0a743308665126e057431788c70bf60c643bf42d98e1601b403485bb0b6a382c14e8dfb0d5e37f202fc00f06fa02cc096870b00be10ec2988424849713ec28a410f8e8a1c5a02fc00f00be05cc448405f825a02cc91d805f002a119c09680b3021e16dc25a887900da01a438582970e22197425284990be60a743178db11b8636bc6da8dbd0bf6075411180f105da0214431410f80d2119c1258dac80bf005423384db025a003c08580b301a201a4011808f007e043c91d805f0956199432b82bd053a37f414b84dc80bf16dc072808f096a119c26d80d1004612ac3328657057a01fc036806900be0a5c14e84dd1c46392c7228e310fba075421082d889bb01a449e88c688ef15a40cf44738dbe152209ec1c702790f3636d854885b3160c3b0424985521ecc9e1420580da01a416c8e2682c3143436c412d801e0df400787cf025904f607691b0825b22440348d23001e04a40968e690a5e24642209257125d04b6034800f02e63824691806d1c5a02cc09480cf018204b473e813d043a102473083770e2201b40358f410cba14a448286cf0dae0e4a09ec00f025201a40b98e09025a348c06980cf004204f410885bd0e223d0499185290b3e067c36b913e827b01a40078129016638d414e8f410cba392429490fb126504b60348d23103102ce0078069112202cc096817502ee395a096c0b3002a01ac0348de908d23e0a059c00f112201a400a806b016637a46a0846308ce3df440c8f808167003c4488175016601a468b800f0252224477b801528d2117c0f88e54816701a4448800f02ea345c03688191caa04b409e871101660a8a09ec06d00d2224400781751c4a345c40c8e55025a3854111813d02c201a4448800f02ea04a477b8d1710323954096821102520dbc453812f11d10586448800f02ea51c408581291dee005406780c100d2017c10b81a1040a129424c8db71ca603940498421241104b60348891001e05d40b08db700fe04f40368e250a6204a477b81ed002a033c060805f096a03948de812d28e608542db854703423964485893b01260754383875310c21d7c3ea82ed05f21012096c891001e05d403481611b6e039400a84b5027a01b4712810b01a2008c1fe82050cca195c24c82bd1ca60a4c71987dd084204b471f82c50f720c6a102c0691122003c0ba8d170e2105860348891001e05d468b9206827b01a4448800f02ea345c01f80471b6e481c727412d80fe01b40348e2501a2017c01187ed0eaa1ccc2c1847d044638cc3188e15057a0afc168809501c638fa087c879275902de0e380758216058a039c1d502c50056039800f00d601bc00a837d1efd0056039800f00de01ac14e810f00ea00549bb908108e241fc037812d1da2037c01c80b70e9201da05bc0df00de01ac7ba806d205600e43aa8093012a0a5c0d4900b1f5e0b2443e90570f420ebc1bb9072802b01d408780b7001e01cc01c806f004a0054074816102ea042c102812d1bae0bb48ec87490e9e1db43cc873b052e371c111813d089a17a41658248827b033c06080150a1e04f40d080a9057e0c6c1fe8214840b05840ba80e9007201bc1028dd723b21d1c3a487730eaa0a5c1e68ee308e23b92102c49302ea03a443c803900ee1d1c3a487730eaa0a5c73d82ed079a081421ed24b22210f360378093012a06a427182c508ee3e9c1d79006840b01bc02f8ee71dc207549de416181d200e4037806b1f2e11c40c08f9500ee1d243aa812d1d5e025416682971ec104b643c924e80eb043c43c800f00e602dc14e803900de04a403581f10e160a5c096817500ea3e547ba8f61040a3e240b0806b00de01b40ba8f6b0072030402f807f059a02440d0812f24864edc7cc879b096e4eea048c2cd0446) (ReplayFast.packedGroup 6 0xf8c4974639a452377c23984790c7229e26a5c3c5077a2952548ca3507822d3a542ce011a9529e615287110d9638a47198a79150a0f145328e1f14cd2a1654283c50a72389c6dc8a86950b0f145394a79952229e41e28a6294f30a941e28a931bfa2a1453c86e50b9613ec31d88351072208c4068345256e28fc0c48e3587ba5112548c3c5152138ce1e28a6e9c5f45cc715d40310ad38a65b68e2916c62d7c70f8b609c532dbc5b88b651c0a4c2433586e5107220944068871256e386438c4e27a612388e37292cc9c4337dc27d853522e1387e98486e50eff1dfc41a41aba56e06ac28b4dc59b8a37da31cc6390e2224bc36283f50e4e134c2488e1f085213c404f84ae9bbb2164383496190ae1c1a31cc639125e0f8c6ee46399c4224bc1f18479148a24cc31c94110a662d041e08a33146a28bc4b093fa8c7324bc1fa83e3054a11e433384d30c72124470f8d4b106610a404f8841095e136c3534e21925e0f8c44f4e1f892200949b34e1b9bf6228a70cc3cb1c2f06241da48fd877a2fe244fc8fd113d385642086a69c1f1384353493b865a24ea705c6eb0cda1c5a704c3c514cd38165ca8db916c531b66368c749c070f045a14c2f986619b46174e01878a37f61de8a529b9f4e946e74c6d8cda31b26fdc3c5077a295a6fcc66b0ce23382637c66b0ce231ba61fc579187d2e5e3358671172d378e36d86f10e4e134c2488435086e378a6fbc4fb27f9372e27d93fd0dca372a6fac3310d7136e62e58db9281d37ce5bd8b85173a2e7c27d853527fa37c68b285149bdf4b149504deba63a215a6f4c05d0899378e3788de29bcb0fc4a224de38db20eac3954de187ea26e26efc4731b8637646eec3bd1bb537666ec8b408b47168c27d90f122c64ff26eacb7b14622d2c5c28b371baa2e7a6edc3c5148d37661e08a269baf4e9c72b4dd58af207e41e78fe49ba713bc8ee4dcda56e372e8b187029b8b172c989880a9b870abc04683351b6e1244012802f0852370c6e28dc69b930cd414b84109b8f1c4425786cb09e64a041da4dc5866a36dc046809f01b61c441f086cb0769370e1d7819f03b210526dbc4eb09a61ae2239cdb708e536fe184941f26cd36f68bf851c9b770ccc1734db9a65218ea6dbc19921f615ba639c66918e518f62e786710c7936c6335810e9b5b45cc5b9447388e635926d5c32d05cd3596880856e9aab19ac8c34d4b94660f045a64d49a61219ac6a2c8251a1721c438c48e9a1ea43c2451ca3707822d42239c8a308e5229e42c91ec91471214244808d11461694159819d1a15228e4748485011a508445183c5114d350e41188349a8319b49d94d3b83b2036a474c485091202340ce82b311d2342e451803309e2027c2e084af020201741734a4b878a0ef45254a4594560f045a249b9a58a1caa4b9c85722e52586965917a92af4ca42f6495188824e5249ec7fb1066145435f863a9277095c173493783ee26e2499c933078a0ef45224933944a0f0459f489f94620f045a545a58b4a227a497c72d0e561bdc2c1490b8de21caa239c473090a1224046819d0566003c45180331216041412a82e6921712bc02e88ef865e0b9a239c4850912023424d8497014a027c23988ef11470abc0cd80da88e711cc45148a586162412451c08d033a0acc01988a5078a2392239c2d3033a056423945a5878a0ef445144738e22169423948fd877a0f1452845a986161a722d2c3af082a076410b44738db6066c10d84730b46242c6d145a38a6216942d185a9276a144c78945a591fa431c2d28fea92571b943748b3c923345cc8788b3c921735542d38da4920b18943504901969e2d2c5a38b5122e6172c965863a91fb144c7a785a51e1d227e44f83c111c10bd60e782f490cf038c43348f38dd6376a471c0e323e9236603f9432918f01949dd48ab83aa44ca44bc1e52549225607f8850883f021c20f412d8cb204b239ec10d0e79138e02084e2912319ac9a3488f83a250ba445c0e50125222618193b0831704440c54885807e4ab2425c0ed109520f6033883c83e307940f8447783ca11da067c0f7019d137e01f84de9107076c0b54881823e510a43ec0e9277121ee1e7916e90f307ac8e0487583be4a2a417c0df105d21ae32a930690c3191c8ab47e9833215c23f0c1990fbb15bc36b83b88d2f136418580da8bfb1a5c2fe47cf8da20eca3d9c31508291e6e3cd88d30caa23523cdc6630cb225523bfc8590e051d4610885c08e8b06641be47318da244fa359c32d23d11abe1e188d88d330d4c1c546978786199446445fd8bfa199445d86610cae23c447992d10b9620d416587eb0bd917f62fe865d11e917f632b88f30bfa24d434b92d10c4223c234bc5fd126a195c479883310821aa4333866b11f61bdc394866511760efc1f188e28bfb195c47980850cd217f49fd461b8dee4b022ffc3e7286917f641988410d5117461a683b48b07134c18586490d35143e26c81eb0e4a166a26ec229284911461e283c71555113e4b98539130110961dc82d12285108e2f888430d51107e03480f32241103611182f904d10df6281856e86331b6421682d98bc200ca087c6e5021d08c63089438840b08c48a841f189a215a42cd415d8cae178c245864a82831a5c06c8698825b0ad417040cf85a6030602b80a88167011c0a0406b80a2445202fc6e70b92))))) (q (q (q (ReplayFast.packedGroup 6 0x31d465cd303077131d691484730b4a0b740cf802f092237bc4998dd9149611e46ec83bd14930f146fd8a551b96292216ec33505c20b8c6db82dd09221b2c01783b90766078c0cf4c6b892e1ad417147dd864a31ac18886b88b4b02342398489090a1f7463a8cb9033606742d28cba99b302941714cbb864a0b8417180a5049e00ca65cc4850e220cd436582e30766125c1ef890525ad31d62428473011a37844dc83f307c61694635c32526ae036a62cc4d31be93156379861e98a307e40fa89ea9823352c5484937926e29325c8c53f12cf15144f5494b81ae0fea49ec1f912f924ee8a385ac925f076410d819f018e00bc248492588964bc247ec8350fd6503240bc11902a11af606c84908c7319c465d44738c7211cc1528479127a249440b88fd0d7a24ec4978943077a387c5ff4943877a2fea49dc6bd11fa205c49e82a5125e4c6423c8b911c8e4aec49d93091bc524ee23c92bb18ea1b946f989f48d7b23f440b893d055e029c06982a508f229e46e286bd1276029c15289431892252c44893091cca316a4a5cc6b0b964aec41a87eb1295250e62a8c591cd6314235ec0a701a637144b380a708f21af472392bb12864c2431d86bb1be627e24a1ccd91c8633da35ec0a712861af43729309106a20cc42c88411c8245b465846bd998632e42e585350c7620d441c88590ffa206c38086bd25d9250e6688cbf1c4632d247ec817127a0abc05380d311fa250c1de922917f9250e23c8a792452371463f8c7b18ae224463148fda63223f440b893d054a11e44a18b911c8e304498483bd257630a26f1c3bd185931d61de8c3a97230ef460b8c131cd6306a4a1c2a508f2378c5c88e470c76172c1de8c2a91fb205c05382a514f224ec914847911fa391c31d85cb19ea4c2467c48fda45211e46608ccf1cd6334a1b0c34506c1205e49e8817128623f449e8817128631d44978e610dca37cc685c3bd137931d649e8817171e250e15780a701a629e46e2894318ea314c63c91d518bd250e053893b1285259e053893a9287029c0698dc51286342c4b389ef0dca37ca069c02501a5259e4b38dc519d1342e27d8e7a9287029c4a18cbd199a37143728cb30a6a1c0442b8e4b10421afc4a5c5ed047236aa40bc93d1296342c40b922918ed205e15788172452251a730c3bd186d205e27d80a708f248a44b18d031b8a205c6734d0ba452332a4a5cde314f2251e1de8c34924b11cc31c893d055e029c15293191cc2249460c89471296342c7368e729cff0ef45fa4e73877a2fba736c6e5014e11e429c8e209cbb13bc2de4e2189f639726f9c1352301342e68583bd17fd342e23c8e4718230ef431d85cb1859252e60c9229129630441de8bfc982311e47238d0b257648a43128cee902f15e46fb8809100e1ff440b85331cd9252e1de8c3c928f0abc60c8df32632251c4a58c11077a2fc2608c6e51c420a9423c83bd1822304c29a8dc78b964b3a60ccdf3066a371c6db80250921252e4a58dc7077a306a4a3d229128e371c5c8c3bd183124962398639055e37cc0538e61127a2e4473989251b8e23f2739d319014e11e427d8e731ba613bc24194850b7a10ec2988515089a1fe402d8805037e062495b4e7389f6029c23c8e731cfe1b9429c8e5c9cff029c6748e7b8a6a392c3834e73a452329a736c5ad0a2e07b4094934297230abc6f9893d1286371c5c7c3bd1829268e19882e6927b4c641528479127a2e3c4d18e6d172220cc723884116b22d7c7208b62972318ec2e58b9526122e42736cb7716fa2e04735d3091ccb390472fc80f107d391e27d80a708f220d441c87fd101a4adc0c481bf0252146c21d9485098e397a720c66b26561a9c21d84db2909373637683cf0e31268e053847916f62d745cf9229173a1b944d181891b99268e0df812902b6268a6e2c08d042250840de85c1032246ca5c7c93d125f24bc71b4b558dd21c0a497c0a709a61244017801d16aa0ebc4974b5582ae06fa49ec2af014e0a9423c92291cc22e3c6f9893d16b22d545b188e516c2172c6e3863b167e20d441c88250fd620344388dc516ae13bca428e05887650326e2c5790ac245e443d818907965114596493da45211e46e284ef290a16f421d8531127a381442b91731b722e4a6e2d229014e11e472084fb174a37147218b669b8b2e545c585cb0c7620d441c87fd1c8d2e965c98ba51b8a2e22720d22908f22ddc5bf8b751702388e2e585351c4618ea6f9c0a7011a134c24880250852521427980db0e22064436581bd03ba0ed25c7cb8f16f62d747208df29cc326e46f783af1cbf12440df802f003a055a72ec70510ae1fec4038517256e04a40c481be81a7034c2484e53886e1242713c3f11c4d392e42b885f0ff6391e40d92ec9c8b040c0de4e4389f637dc40488070ffa205c9764df388f248a46f98e2189de37d26f9cb9d173e2e146f985351bee388421d88070252205c9754dc7814e023419a92d71b6e124c2798dc70322036a720c0a708f2134c34e92291ba611046f94e378e221b143934e29864a1ae2713c6f90e5d385e40088269c071bdc30f4639a63218e2700ca2f07822d226fece031451377e70588a7914e21ba685c6eb0ce218f46ef88250796342a6efc4fb0b9e1bac31e88351072208c40683431c2e4ada59bc3cf166d06ae27d883510721ff440681aa94f3) (ReplayFast.packedGroup 6 0x37cc53b87511ba929de2778d0b128f28c455387511da9168e3e781ab0c7a25cc2778a8f14ee13bc2d18b9d151a1d444a345a389de11e437285a3014e16f42988e2094ef2dec53b8751171d2a3e5cf8a8f0ea239824b9c63d0f9e391c23c8df51cba25cc6e58b5119cd372e6e58f0492e725cc72e4f0587862c1a72ecafb07862dea6facb9f07862c8a5a8cdcb13770f0c5904973973a372c5c249018882145231ec62d0c79202e277875112e518f631487cf101613bc0d58df5120217042de853116a218f473282111de118f623c86e522e6215c41083bd1cba08443128f051be618f44dd4f05a81e304a72ec97314152d4672e8b509de30ef47884e5d84223bea5a8c3c3143d24066fa880b03561f3c89e847909de17042de85311b7e134c4808a351cba2aaa480cb5112023bc26dfc0d3011a12448ee801d01ea1c44a1480a90d960ee41da82091b7d240637286b922e6215c3888807106618f436586c50d8e4adc0c483b9076a0a94102840b12024aec30f8b0e9de32a7c5148211077e2d0a5a8caad146e08445a84e5d877e08445a74df590161f3c2778df509a6477405385a294230f0c508463d8b9e13ec4038833109a4adc778863c974b21cc4114b459e0a2d12411c6710dd61c5a405d3190f9e11e47238f0b1e26208c5d28f191e3613ec40583c31cb9202e2e5880b101a209495d83c3054a4d1455e83450dda1b0a78dc3c315fd3c661e18b12974b11e45d28f1b1e323c8e1e18ae89e3f0d14a254f1b9e2a0f0c57b4f158a6a3bce3728d4b9dba1c125d2cb751b960f0c5814b7587862be259dc27b1a95208e789847916ea2e4c5bf8b89174a172c27d8df70af20a94404880d268a21cc59d916f0dda0f2c779882296eb11e478a8b751e322a8429c8f169e3313ec2e586e51bee15e4404880b101a208c412887306864aec9a5917896eb2dd454f85351e2f172c8b98857104220cc2f682c725753c5623c8b771b962e0a789cb731e1f0f0c57a4f0b9c8e1f3c23c8efd1e1e3c2a788c3c315a13c2e7818f0b169e372c5a24f0f9e1e0ef41e18ac71b962b42787c3bd1e1b0f0c5624f0b9e0a372c783c3bf15553c161df8aa09e072d0c1df8a9e9dfb3be477dc3bd07862b4a77ccaad16a30efc5a84ef7866a11ca60cd3f9055e3062239c5a308e64fe2779c3430765391e2d1847306624fe20d5cef30356391a77ac03105793bce0d085a29de30a9477a41ab878a06aa4b9c08d09de25cc38885c101b2035c6db86cb0816457c1d9819f005a0af272ecaff1bee2c2a4b9c491003a374ca1080a8835706843e7847912e6168c1e38451155a06ac7208623154925ce0d085a31de60f1c55684410a7225ca0d5c3c7153e20e40d5880d0a6239747784ef583120d0c1dc4ef38342168c1e3931915453bc654f8df715411f3e32e87ce9ddf2a6c1e38a249dcf0f8c2d24b37966e209a770c353268a0f7437a839d040a0e2a741c3ef26cd392e1e38a2e945b1bd41ce838a93730f1c51648ad83360fd491a856e8f9f22b43e78e830fba26e47258a229d073a0c4564e6b8b921b9c87f4dd9868a1bbc39c48ad9bb222b43e787dd1cd537661e28dd89dbf0cec2084dd98f9e22b46ec4db98df60e3a456d319115a36e43e787dd1dbe0f0c9148a1c9dbf48a451a4ec996420f0c5ce4ebf877a28b2456cdb90f9e3b2445687dd1ba922b66dc8485011a3b8477384ef0b7a1f742988edf09de170452688ad1d7d3b9e7648db90f9e1f7477383c3142614d476f4ee78fba3712771c3c315913b861de8ec89dbf1c1c76ec8571db72084a074ec99b723b243ee8a309dab0efc5a54ec99b723b6c27785bd0a623b5423c8ec89db71f7476a8479145614d47644ed58fba28b2764cec9281d3b461df8aa29d93207c408880f10ba4aec15287e122e628da75fc71128421b2c75f4ec386761ae275fc20b22ba036c35c83df1d6136e63e783c51b713ae627785c09c47200c3c181869b7336e465d492f925e2d2a6dccdb91c453ac618583b29b73172c2428479078e316438886c90d9615bc0cd8db90c6a20d43f5940e9b73023445c915d08f2199c35c84f301b636e41ef934886530cf41944eafa35e2ab2756c6f10e4d282e1e18a0a9447281c1df8a229d071f3c1e289b918b139b637387029cd737f45124adf95be0f0c5ae4e6587862872725c3c3077a282a723c3c51975390e21a94269c83173c33886349c470f1c5514c598782316270fc3c315bd37f61e18a0c9bf70ef46f1c3c3158137661e38a9a9bab0f0c50c4dc5878628526a5c6fb0d3132ee1e38aa698eb0f0c5664c6b877e2a9a62cc3c715312cde400851c92e74c744b94b33886e179a525c3bd149d2926285819d0add26e61f189b8948b0fc437c872a925f2cdc5cf48a38dae0ed23eec1991ac91f3e23987e10b474c642d145a58f9e1caa2d1c4730b4a034c04685a309de1704388892f0d960ecc62c87dc8b4711cc2d282dd126611cc63a85a51bc248a416e84791146168a497c1d903ba0eda451c3bd1492292a2d1c5a518ea035c248802f003a05642148de1245211cc16e8479114607740f183ef07721b2c6358a4516822dcc5488dfd0782168c51048a39bc2035c248842924520b7423c83b3076e0d0c3658353125e31ac6ea8a451666172c5488dfd11461b9427d91611bed2cce5bb8b93172a168c5994c7588e6)) (q (ReplayFast.packedGroup 6 0xe948955015869a0e8c80a5073837606f4832c05302ad3e267c48572a0c7152c386506198120efc5774909877e242282fc43b2309416e0da836aa0af0f8c96c904905792eae5d593dd136d412606c830b209141360c884d90b2d41262cb872c909321242d5490f87960a9496c48cd919a0efc48750478252410e1cb836a922b24541df88daa0830d341d292dea07b19ac7834add877e2b7280dd01b1f9d40ae2bc86e50a6a4b0c404886f1f9e45e480dc1890796174280bc43b094d308658583bf184140568a18368a0232b941df8bfea01730541df8afaa00f2b641df8bf2a00b307c1df8b069ffb14ec4ec4ff78a8227127f9c34d1f4e00cc7ba80d107f64b627f7cc37077e2c8a5f8cbf1077e2b5a7f5cc011c170efc5734ba5974a3f3a424c81b109130be3358dcc97cb0ee499b83b4974b20345d24bdf862e1aa238bcbdf0dda21ec617871697bf2f947058bde99cb19a467246bb908220fc41990f30e2e1c7435d934c9fd3031c2ce4fe78cd61bb438b4f4187c63d027f2c3fb22bd3f8e15286369fb7217440986089fb304d49ed4f69844a1cd43d882a88abb15747b485629f330e6c9a282051c6a06547cc4fcf89f64f327e6d3830e053f2e7788b4e9f8f37ec7e2c823167d2ed637486e717691d0633590f68a331d0428c4fc1868a1ba41bd401f876a0edc00f83571ee93efe0ab8f48996f32dc27d8c629f733ee45c4853316c13ee629f853916ad3ede06485d2803f022400f8f6a80db01b41028fb59eaa0eca7d8c023046e0adc06d4faf9f5e14cc29f8c4a9f5f310429c8c909eeb3dd47af4fab87862bca065c0890192032c1fd8f6a9f4f02240148dee9f4b22e4470c3bf11c12f8e37286e90dce2f8a7cdce351f330f740c8816b07113e5e29f8b709e871bc41f18f2922d213642cb80c91e853e5626884d31d593e4e1a6814d04b60db27b4c1891ed13e462e786690c6d3e3e3748b2e9f1b2a747c5c3bf16813e26268859c9f0315044ce4f7f9eee2dca7bec66b21c63dde2bc8b649eeb034415e4f6d9eda2d9a77ccf731aaa3be27b9caa9077e2d32147c413051e10527b6c54313393d267a483b503ba06ea7b5c3b5076e022c7aa4f698aea1cc27b1c08901160eda7b0c0bf019208749eb4f5f9eaa00cc7acc1951bdd37ce6f281951be53d5e2a289d89be737946f9819102d53d561ab835900653d460448087037d3d3e3748ba89e830edc1da808b0da23d02398c7311e513d361f184129e9715442934f49837606fc07a821c9e8f340418b8b209e8b0bfc15e4f4383ca174a7a0c3e322be0edc79fc30b0e513cf63748bc09be70d4c1f886f91be60e4a79cc5971e6713643944f2b8766218436c4f2987c61caa793cbe90e093c962e78671269a4eca78cc20d08293c461e18afc9e170f741a994169e0f4e048f64dcb87963bd232dc65b2631174e06a81eb22bd15fe1528dca849319ac37691ed21ee215c42e885507a20f4c419873f21e64c2431a86a90d4e15fc2e980f104912b1e1e183bd158d3bde0c485629deb1bd41a98ee787660ed41028191032a505a76ac2a51d930d4c1f883b29ce700cc1ab83189cc30f0c7304a7994f23b9a5f4c6e50dd22fa2730cb1f23aa2c8a725c1b1033d32ee02980a898eb0ef463a4a31928e32ec5184e4787862b9a720c579190138de0da83b6969f3c1c5a74e218df6178436c4e1f8af2324270cce4b154928de1e38a369be708141d94def87720ed418482bc9bc30f0c5654dd58a7e30642f640d3a8ee034a239c4731595372e1e583b69b8b1b541d94dc388a228d260cd0fd0e012dee2968a2388764e2a482c35307da0eca405c6df1c711a0e281805d00b214b22b0c579101221bc2b081ab9c3245e2069c1ab01a62d743418e1e81a718b406947cf87862b9216ec6db06a61bd436c40d38c522dec0d587cf10160b746df865d1446034c269890507be0c2c3bfd3030765034e3e7865d05ba288c0d580d3227a023423c8c19098e13cc2488711006210dc36586c51b860f7c1d982050c3e1dfa6e1c0db057a0f841d94c198cba3b0a16ec65d1832370c16e4c19866a197460c480b8cba2dec51181ab0f9e11e45b08b6316b237144058a9b16ae14fc78b4dc58cba3bda6dfc3c315c51dfe1e18ae50efe2b72685c65f25ad31661fd83b28eff1b943bf8e4096f706ac7398b7a87770d4c1dd4b9f86b20eca5c7d39328192dee0d58b3f0d06208e1df8a9a8d07197c72344739c82465441141ab835611cc3418a2314ee31d40d58a230d0611cc548c3bd14ef3b545534a238f9e11cc53b46838f9e1a0c27781ab0cba11cc2e08a231b7d2a3e2208a0ba81e4fac41346838c521974914868292e7282c4b946838d061f3c0d58473144629dc0698491006210a45478687057a2a44505c3bd078a282a5a8c3c51b892a4632e87110b4a1b2c6f0938909e645f2341c7cf035611cc3418a7787c61cb42d284d30d0e3bd424846838f9e06ac5b485cb08e6197434180d3011a11e453b8491006210a45a886670d0e18d415e8c59106a169442c83f501b613cc8be8a91145614d4548917b1c012d460d58a8f8cba38da53bc1ab144719746f7497398b2288a239c65d0f9e034c04684731bc237bc19241ab8cba06aa4a3c3c30c7b0f1450c45a396920efc55241aba45206ac31e89730f9e13bc54785a31cba3b2427786e5128e) (q (ReplayFast.packedGroup 6 0x4e327acc68722ba2f0678c80da85bb2f0416e92f319153d0e1e18b82991b2c0c1df8c1c907f4fb441f4bc197820b746464b8787862e1a786c4410a76282a770c3bf15ed37e61e18b6697830b745e08b44998f2c341e18b8a97834ccc6638df91e863b8416e834d074640541b4836b047206c420983cb19262f0464786ed144719ac51187189c1f00b47ac4df985ba2ba416e83bf180533ae05181c0968b3c8c5b34ac7958e2d12672c08d2415331e0cc82dd198e3d0499991330da61b5c8aa8fa7076a0ee46f783cb07c20f7c15282050046036c24287e90aea136426a8c5519ca350c6494ce59bf233946754cc7998e0b745634cc783320b7483d8b44936f26dc1df898e987f189c6634b95831206ea5bbc4bf0d771fbc23d42dda5e61aec16e8b7596d22d361e18aea96332dd45bb4823962a0f0c5ca42dd85ba3b8441192f3069a0e8c80a836b031206640a681b108260f2c6408c9d1c823e0438d886d100e4e5c621471da6a205b401683591bdd1aee5a686bb1cbe2c645a686bb1046165416e871d266630fc1e183a70c4e05049e58af0987f15e41d3862702822e5c8564a23a3ae4f8a38ecb4d0d76208c78946bb90460b74770834d074640541b4836b031208e4094814d036206d420983cb0d7632a42bc871d10da201c9cb8c468e3b45bc5e346bba666105c18a8413079630fc2bc86ab0d7621b4403939718911aee8b78bc88d5715e4448866b08f21c7435d86ab10da136c4108a23095130fe62689e51e1a4f6a5a6c823163230fc72e8b4d26663c425a6cfbd1eee19ac5a688710e7e383a5a6cfe716993c467888b7c9eef3df41e18f769f7b2c04641c3c3170130fe4118b1905ba0d341d1901506d20dac0da8239029a06c4209841707960c546448c83266632142e5866b187e1c7435d886d0d56208441984db1f7930fe33590d9187d3ef69c58635087611e42544f0d8ffe20449f14b1985ba208c0cc913309f21b4c36b8fa707720ed46f7802307c20f2c10282a503324054770915526664d9c24287e90aea49f426a8c55163a2c6472fcb6d1beb0f0c5774b199a8619ac3388b9707862c626a1d157232a1c7258ecd43163a37d26a1cba307862c9a58ec5cb1cbe0f0c58e8abf0dde19a41a28d4322ad397e5568b9b0cd216bc72f91569b970efc7864c0f825208e41b6495785060e3a2d7c5cb0d520b0c165895722ad0b7699992f305ba326416e92f31f7e208c9cf8c05077e16ba5dfc3bd1ee52d366418bbf0cd63bd41e5871c959f2b3c5a6467587862d0a16ed3331f7e303c16e8ac315e216be7be8ae713162bbc0fd866b0cea21cc40d84e10b5d19d643d871d1b962aca16ecc0f05ba06247df83bf0ce92dee2bc8c848ceb4ccc60583c31f1a0d3433a8c0118122dec1cc90b306d605345f74b7b8cd619d45d48fe710da208440388331f9e157c8ab8bef09f20b1c0a68b7a981f208c57a83bf181d3e063768bc29efb15e45734efb8dda2cba16ec2dd13af0ef483c492f8af2275a33ac57918010b7677d82dd069a3d841a988231f7e16549998f7f0cea0f2c1db915f05fe0c2c06280d909ee24bc84783cf152e422c59c46759f7e208c16e834d1efe3bec7b0835906a605b42ca9333034229dc83b8f811efa3e7c85b8fbd1fca018c94481cd0622020406280d905d21e2c872821d09ee19d47ff90e101de02f283bc8231f7e0b741a68a771df60d4c7b0933320ee3df653b859501aa030c06b84f70d3a423c1df8f7d1551422e33583172115423e5a68f7d89c23df283bcf7f0b2a3f9483b870b211d41de188870b27922dba77dc2dd069a208c77e42dd85ba450c97990771da10b761da88231bde0ee411a93331df60b745f281dd037a1b6c0168f490036450c8a39077240e50f26a2cd4522ad451e9998efb0db61c2489e4efb90463efc2ca8f491bde00c4016850d029a148431391471df60ed41e583b9054a0f0c8a4886d1066458663a83bd22ae19c45654efb90463efc2ca8f491bde00c4016850d029a1484313914710463bea8a3c1411f023dfc53b90e5228e2dba8abc5cb0c6d454633891c6a2932bc46a08aeca28f2e5c3348b9aa27b4f146f74fbf8332208c89986d71bde006c8a1850b0a0641dc7df5133833215cc97e84851f6e1672892c199069a17447d38be50ba607742b88ee3893a06f2411cee3104544861d38412a1eb24942228f5498530ef461450d5877a2b3a841c5330882092a411c823077a420a567c3c3159d420e411907987862b0a411c8231f19418e1df8a9c9047208c1a6814d2679208e83c92f320c6435441183bf154e2a7c27d908315452b6e1df8adaa0c71bc41d29062a1b31384a028e14a0fb0d5c1d5907ca1ab2d2c5a18b47167e14cc866c44109f6282a83ccf8d069a066483c50c9a2d2136448550c78b2212142b850c3892212a2609c4d10b2d2be660983bf15f1430660283bf15d542fe2698e43092142e695b941d0c6942ce27d855f10121ff4859853713160efc4da50b389f6145c094933c9c2f0fcc8b4830b25b1146e28d8e1728193b8e7a081991e853b4677183bd1da13b8e7718b46a16331d453b4b11877e2c42857c3bd153d3c367868b42a13331d45a5509182521472841c533151d2c5ea3a85eb0b922c5a6f1cde3167d41fe6f783b9005a00c42868232a0fb45a418582bca0f70d3483cd14320ef) (ReplayFast.packedGroup 6 0x215442f8859100e43cc40d856122f2523c2d685ab07960f441e984b901de17443b081890fda157c27f847c91d321ec4d882c30ba623a42a1880091d30b1c4e389ad0af244ec1d0823922860dac9f181b1103e4bdc8798fe713a12006372880090f74e1c4d882c30ba621ec47486e5132208e45dd487b90f623a62a189b290f7172c3728bf10af221ec3808f171b6243bc42b885f08f2208440d85eb0b56197482f487b95822ac4474887a93630b0c2e986e515d606641da83b9228637bc1e583092256008c4d883e1081214fc9588705090a21543f490f3262126c69c38199228644ac1dc82a50dca26c47db839717c926c60cc85710a7e11e46e345d395d6174c7894873960213ec5568f1f157d174e57588730ba60b0c4d882c713e233345f489ff172743648c049f1858e14d42e5907b13872f5437486ab21fd26c643982c315d606648a1913309f241da439c5d305862bac43987cf16c521ce63c82c713aa2ef42a188158dd220064c886ab847244ea2e9c2c315d6174c77e90110d563fbc808853520f22eea355cfef0a6a4e3c35583bf1dba2afa355c5cb175e1ba435582391ba91aae1b681292302270a2e9caeb1dfa0b0c57590110a6a174c0cc8bf48ba706641dc82a5076a3e9c1618aeb17ca174c0ee92fd0ae206ec27c84790252145c3ff8801104a217c95d8f2685870b7497982c316261aac1a68b928d574bcc16e82c318d22c4c66d8aeb19f227c46158be719822e4c2bc8cf3058e27dc5ed853713621fe440a93db0b5a04a40f6836d228606247e786ab101a0f2c43992d91fce08ac67a82bd065610525f3c2c305ba4bcc4f88c2b1626350c5c949f1877e2c4a161cc5705860f0c16e8b708ffb2bac36b913285870b0c16e87fd17ce350c65b82dd13e23c346734be785ba1ff46104b458cba12ba3fecb450ffa0b1e1a68e0f058d1ff61618b451a860d3457582dd19a61ff46658be713fa26c43fc90e0936315e48798805203645ba3fec2dd15d60b0c5a28d4319a60d3437090b30af24b4c8a181891f9e202440687fd10e626c4870d3db21b304a482d49b193623f9c9438a00a1670b745a28d43190d334e6818cd309f63c34502505b87420daa6a1c34d20ad315e16e8af297eb450c5ddc39722552d1616e8ffe8d5715e47e791eb22dd0b0e16e8ae3168a2fd416e8c6315d631fc1a68e0f2166315c1618bbb058f4d141ca82051f350b0e2bc86e118ee172c57190e105860f2c96c82a521b219ac7f391950c6d0b0e2bc834d0dc24a1c63d866b1a860b1c16186ab0742416a870c579069a1b8463b85d107720f2c1528d430cd643669438c7aa1670d345fa9057833232368a1913a97eb0b749c64bd78aea13e497e4aeba5e610148598aeb1606316c7a192f3069a2fd47a083e30332064496c89eb1962415c115912b06da0e5409493dd17ad2fd69798c8c95d742cc20292f315d63d040cc819117ea43645ba4f598d0a3d6286cc53507c60d3496c9057045644ac1b6839502523204400885f0e0a42de3748bc29903145c27d8c8097eb4bcc2028c4295d710145fa92f315d52fd620283bf25e6301256dcadb17e942ce20290b297270f0c5c950b3a5e642b616e8c9aa11f2c4c1df8c2a97570d341b6812917552abe5668ac5155e172c27d8f1e9dbb3b74878508b8fae1d4a83dc4fb20ee41e611c851084cb204413250778a6a0d341b6812926fa1c1a831c80d27a5401e1609156999f4a1c6674fc5829209641b645af8b5e2104410883327c60b1c8ab4de3877e378a7c0cdfb15353b861df83c3167d23f647e91568a231444383472f8aea199c3974b4587862d82202c4051f022d125d3c3c316ad10162028df31e8206440cc8ba71f8a14d477090071bea172c72384fb1e3e0f0c5594f1f8dd23c7a803c5351be63d040cc818907c63e3c5b68b650b9613ec97a8807106621342af83430aea0ecc39682a50cce18da7e2c2dd1f023efe7d58b70974f3e045d38b529f0310147a0819103323b861f1834d25b2415c115913a880b3b841de840520c63b8279ec3bd20c53b862028c0fa0f22d025d3c3c315a926de1de8fc493231c04288d0fd27c510161a684050a2226445d38c031be63cf477083bf136e2c1c2e59181181e43fa7bbc70110ae20843fd93e3181e145a5d3c51105ba30824c8d0070a23264420282dd1be60d342888ba912030efc55945119ffe1ba429a8ba70e0a04a442b836d10421fec11c851112013d1e1df8abc974f14d438288570ff6145c27d8fea93232fbc1df8ad48fab0d0407b8101037910161a682dd033217448a183b91bde0fd41b6802302523efc27c8405054a431c9b3809d037a040c80389b70a76401464885190e0e10ec42b84a910663e02202c6e1250e0b749798fbf09f206646f2834d22860db40948def00460ee415285d107ea431c9b3809d037a040c20287d513223ef45d683bf1571264629a853713611f565d383bf156110161a6819922860db40de81ed025237bc018801b0ba20f2c7bb9387080a26f41df8990880b14dc28b880310021f5442f8c0922063d1c2024f77869a06641dc82a51eee3ef429a8fff95e60efc6064f7783320d341dc82a51eee26ce4d983bf13113efe0cc85d1069a1b8489e872325f93ef628d851708761ffc25488251f0311e495d4f779eee4aec23c844d09513dde41a88592206)))) (q (q (ReplayFast.packedGroup 6 0xf4e370907f0de24e121e8c2331f4e06642c483b51bde22b41f9802322b2431c06d42dd8dae43d2119c3d304664bcc1e882dd12ce336a1e9c23325e60f44581857f04664bcc1e88b031e864bcc11983d107a62c0c1df8baf18390f4e11992f307a22c0c1e9857f869a3d0a1e9c23307a24bcc5818f4304660f449798c5b07a632c416e8cdb15d633743728b03077e30745c989ea87a74bcc11982dd07a2336c5758cdd18b62c0c1e98f4287a308cc97983d1192d0f4e1a683d287a34bcc1e8834d0afd0f461e892f30aff08cc5ba43d18ffa2ebc1e8454d8dc2450c89e836d09f24fba1e8caeb1c1e1ff411992f313620f441639345040a208c7208e3503223c2c37d818916322d345ac8ba517190f4611992f316ea2bac4d8859525e608cc1e888d105ba20042a6871d193a39047cf89e722de21bc42c857f220640ac4e549e787960ddc96c820520a526c6979823316ea066464687fc935b053482148d18a72310a400cbb3179e40ac5ee47fd84664bcc860457f979e440c4f343d1a5e608cc85642c3a1ea14b2119c233069a0f441618f05170910161f18f410e5206447ac42c387a2200416187fd078615144c742c38ffa101440082c307a208cc1a9857f0786234455b8af7161a0924a3b8b088493172c78f8db10aae09222bfc7fd080a15fc40047fd935a1016119834d07a21ff43688405158d1ff61e88233069a06647a08ac6858726c41618aeb07a208cc1a983430ffa172c1e18ad9156e2bdc58686e909f6213442b91ec8aff0f4411983530dae066497e85730aea11e41e18ab7161a1ba42bf49b195d626b61e88233069a1b2c5508b8b0f924a1c5c343d185ba0f444d6853f0a8227f24d6c23307a226b44d889f106a627cc5f48c7507862bec59185790e0a2f4473049f384660f444d689f10da2101463a49f18dae06648998f4118e926c64d683d105ba26ea4d6c3d104660d345b647fd8ffa08ca493c33901b515fe382885710aa20cc87992bb0afe45e21e8c80104661b4436b892707a210144d683c315ce14fc57a85791b6226c2439c87315c926b6119834d0dae249c1e886d1080a3dfc1a988011f1e0b747cb8b731b622f5c5b7494f89f6512a493c9d704660d347c6480185ba2bcc16e8233069a0f0c5b8440587c63d04794904d0e510f460cc8f4122650b662ef82d884670f441198f2287a308cc40083d1170a2c1c0a6836b077e0e8460f43d184662d9c400814d06d60e841e88405100205341b586e506da450c0c887131c1e249c42b87050a6221ee43d8528924f1014400814d06d60db411c914303221c4c7078821271610ec296887b8a0a26b2400c3d1080a1b941198801170a317c43d89ef20ae2e4c659487b84664014400c3d1046620045ab853910f5248e0cc83b490f70f447798404900320041e882330a723102400c87b07a22004202487b87a21014372887b124e0da243dc92307a21014372823310f60db4493c239132121ee094836710f5248e1e884050ac21b941198d4b189d21ee43d8397077e2eac5f9487b931e056c56c45618dca06641da83b907960a944f84405846610144938b66880b10141e8823315d6319429e89f2880b08cc7d382dd10f62e144a78ce90ac2101243dc233124621ec5b38baf829a416a43dc92307a208cc56385cb029a21ec1b64b89a1d2254e222852c9247172c1e8823315d62e2c58683bf184644ec43dc23904c915860a6892306d90f4611982dd171208cc16e82c3029a0db44a98fa7124508ce43d853f046637d41e8423387a2158443d823313ae15e46d88e0f07862edc4c58af115662f4488149b18dca2f5c57845d38b9618d495d82a505ee0ecc1e58fc104520aa43d887a50e6a3674121933e8467174c2e583d10ac221ec4eb83c315ea1b7c2aa913f07c637cc0c883b313162acc15290491e3e440c15e84f910ae08cc41986f70c6e2bb4334947715e11f2633585ae87a31f241e882dd1f2d1f261e887c916d906ae42b8855100e43cc0d5855e8f932ebc2b0887b07a21f242bc8db113612f5e5e88704936351dc5b747c987a21f246f98b728f930f4459783d110f63e3c5d7947707a221ec2b089b117ae1f245b74bd78aaa15d47bf899d07c6440c39683b310ae199c152883322ad2f4642a885f21e6206c8bc85ad079607b48c94bb7a68a08141cd8f9a975f2bac2b085550b2a21ec2e985791b620f4416e854d1b4a4a1c5b74b799db62cfa132c2650bd9273e1e58d55230e3c44338862516f115861e889cf0ac227a24ffc39b1dbd273e1e889cf13d3391c5b249cf90f6174c1e88199076a0ee44ff89e90786273a4f4c3c315de0a941e5819913d245ca4ffc199054a14fc1e586e516da27c638289e990ae215441990f3257645e423c85750ae1273e29a8ad4938f0ef456149b3a6ba38847af49b187a23e3243dc2dd07a23efa2b0c199076a1b7c281874522661c8c89e43d1924e0b0c2e983d10dca14d42b0902b07a60b1c43d89e917a2440c42b87fb22760e8411c836b0252145c35f90fe935b094412c83971fe5249e0a6836d052e0daa491c25904a243a42a8852891d3094412c803290f714d440045618a6a0f4c8158f1520150f4e3728199076a450c1e5836d02521c1442b88550ff643cc28b8bd722f10f462e982c3136221ec16388e918a6248c49389cf176e15e42a1910310ae) (ReplayFast.packedGroup 6 0xf4c2b0cbbf159d0f4e1e981bb077a31aa1e9d0990377355477e415b81a206ec1e9856102b50ffe474836882b724241ff896712120ffc4dd8b2715fa3b7455d8993208e056a4ddc3bf12110ffe1ff83bf1c5e2c8a1ffc3bf219a0ffc580495d956a257455f4909921230ec7798c32921324247178c36921324245698ac512bb1b942c549098f92433460d45618ac20f4c484895c92cf0efc58f49099be60efc4848ab892bb15846f983d3175a2426374880d9c561c022b0cdf307a6158436190cd15691b0e37485af88822e3a2b0cdf30ac20f4a2c5c4fb1eed15861df84731e9e3dda239c4fb18010f4e9c383d308e51536335938122e511ce2398ae115822b941ffc66b1aaa0ffc7834473877e2fec3e48bfe87a71b846f983d315a910de44681bc87a710dc4b383d30dee0efc5fb4437877e2fea1e9c2331f4e383c83f8025119a0fcc36c89b10b5e199c393858d1ca6242421b87fd12ba10ec5da8b8e837703440cc83b507720c2411989f30b164bf436781bb0e0e215c3fd854c83774e1c1e88561202103461e9847306a60d3436886cb06861b5c11980d104221c445b88dbf15d62d244dd82330422172c65787ff1e36279c39c86c30ff2203428b8129038206ec251818927a61d425a4c1991dc615ca575c233164a3d04794857503123c6c4f38aea81a30d347e5403586a60d341ac86d7046606840cc92fd0ae6162c046848902e23f940688f55075241cc01a80a30b6e16e476b90a51f063ecc4458aaba4664a224f4c01702ae3d42239c23306b227a4239834d216111ce119835908e627a61088aab075a4482239c233069a2c645a48473219a27a2239c5cb0d9648a41a9834d06b21b4436b819925fa15cc2ba8479275a12740df81bd0b6e4db43868627053a2d2c5a68efd077a11ca5a6ceaf155a3beca034b4b888214525a4c233069a1b5c59290cd1b962b9a592c58925f92c661a68fc6961b47dc27345ef826a17ba584c2a511f92bfe4108e14884711042114a8fa19a2b1228ad14520310f4e1e98515151d2ade0c88fb6951f329c7ff8ab713ce2a3c6254ab79416321a4f8c65d261a3f2a3e7c65d046606643e780231bdd1ffe3768bca8f9f06643ee83b5077245642c3858b26cd17c641990068a2b08cc9998e0f13e22adc55581890f9e311c27d84410a2a1ffc3fc8811100a157c2ba8751194a2bbc26d85f109f614543ff873f05961ab23e7c9f1156e4ccc3e74afb8b3e13a42e24aab8466084480a9072954b15d42bf87508f9f1f3c8668aa518911f3e86682330f9e2aac5b14ab7956e4182575c4411be2157a55bc9f1219a4ccc8779011154b19ac2d78ad493e34ccc4f88a0b04662a9472e8aab84220e8c1b48293082d2a9e063859e954b2b9c5528c848a3704a4220851a954b259c3e48c3e941706641da83df07c227ca4f8d33313e23bd41f683ef13e6382c50549f1a45227c47f54a0b9836305c60a87c9158927ce7d38233033237bc8ac802301b612142c387e893e3383c1198199224a2f9410490728bcf1b6c37888cd07e6179c36c49cb89da4af24d8c3f503220ed24b4c4ef10c2163406d809d283523461f986870e51179e0c886db07a23e9c119843712ba179c00d844d11a123862c6872c90c34b9c39343d384663e9c1e9886111c208447a083e3082a06441d982ff057a008c4b1c57f0ea2163449348e18de23bc245cc3f307660c2c396486187a208cc7078fa710c2275c1e9483989f62b521e9c3d10466383c7d383d31072238445c886184223d041f18f29082a06441d987290b1a081417f8861057a008c018822b1f6215fc2868491013a233438784aa91c31b1437886f7250e2e745558b9912ce2e8245cc3d310722d3c1e882331c1e3e9c36d933320fe06240c88025119a1b641f985c711c22a9c54d88b9155213ec21b895d154a19a450589692171238611986db1f4e383c1e8907f004a23341f986d9266623844b18f7292d310ec23c87fc92c7064411986db07a23e9c21b895d077e2d2c4b38b4892bb08cc0c8857f0bc23d7c05189150b1a4b8c72981c100b61ff248ac7270b821a4c9714839846620e446dc21107c60e8420948398dc24a1c48a86f10dee279c41c896311b625a44b3895c9073272c0c881890dee1bc411986e1250e3e9c4d88ae316422c9458d85cb0cd2282c85c843b08f21ff41f983b3054a0c2c8ab872d20c620e24f3c4fb189526c637b86f10dc24a1c4d849cb8dee1bc411986e1250e3e9c8a183b51bde0ee41b683f307ea1c8c01182a5025215fc2e081b713622b8c59084fb1f7926c61df89b11871245611986e107a2383c7d3907f004a208c48a82330dc23e9c70783d120fe009446683f31f8a1b640c89287086e3d7c65589cb15e510de21684370ff9272e36c85e1077e26c661a89671861208e007882287a70f441198e0f1f4e0f4c5bf86db0de241fc01289cb1e050f4e1e882331c1e3e9c37089b120fe0f4c01289cb87c62336795872887a70f4437089b1119a0f4a4d8c6f10dee332c6678aff198a259e33485ae87a708cc7d38e0f07a21b841e98025270a208e37086d903220f447d382331c2e208c99e48d18ffa3e5424848238afe1b840a481b10b82163472992710ff900960c886cf0a1a009421684350ffa20061f98f3f07651ff62bf84a9036602742e0858d01b515fe27884e901b5)) (q (ReplayFast.packedGroup 6 0xd429285210dbe003c886834290e70a944394343919a0fcc1a1401f806a1b7c943801e918306642b9401f858e007c7e5480f95f603423a2c23303321d141da8def0772456455b85870aaf008c9b34235841206c45f2401f8aae007c01a86df046648a411a86d706ae0d642948527124a11149d6849f045e16f42e28ab703621c5e2b9859e846b155c1cf8233006a48a42ab86df003e0eb4068857503320644163859f01b213a426c84d507f617141d981b1054a081415e85290a5e08d427c843b18aa203c53b8ca90e2e21b44108b16901f503447e881f101e230477e83c322c123065cb8b1c9173006c00e844b01460af40e080d923be430a446c341054521ee17f82a290e711e431d47fd818a030c1fd47d586060c3415147b39f4e26ca21bc525036206d42e091a509510eb61198be51f6e082421b401f806a51dc2ab8233006a1b7c38883ad0d561b5c2948527124a111424f801f03621712355c2331f4e26c41d98635056e0c2c39486cf0a4e24942228f748c6b1ecc2f840d181a206c42df43ad846600d436f87110aae0b1c1f883f307ea18d436b835706b20eac1d68527124a09840b887d5275a127c2de88790d560ea482e8ca7215618cc85146ab84661b5c4929159222a1b7c3888527094a127c9d686d103421c3414586ab0e0a1c6e00782dc8e0b244c1df88d68d571aac382871b0c6612fc8138fad1ee241a471d8ecf20b2019417681cd01e200ec73b471b9d0a4154844906b1dda00ec11188e28e0b39e484290671dd200ec11288e28d57402480f8633204518d61fa83f304663e9c00785f18afe16f42e2858d25c5174e213845889db13b427a93888aaf0b1c01a82330a8e3f2a2a6c50122ae11e41528e37095114062e5863489ff0b0c36b8b250da21b7c1f983f5075a456427f93d7037a036c2c6888c89ff477c2db850109fe1c9a161c6d71ea20b0a280c525036e12a227fc4d319c910164d88fa70466151c1f9857f09fe10142db910d122a18ba27fc6df07e61484292910d068510161f989b103820f4c04e858d27110f4e4d888b90afe17021a1c2331f4e26c42bf83d1227a1b640d887fd0b82134472942c782b600d20d5c34d029a0db48a1819106d6383c43d415b869a05341b68e0f1f4e3f140078251171223a2068c52f093e16f201ac0351f32056c06881ab058e2b7c5f4880c858f03440ad81ab15be00d47a0818903320b1c3688f290aea397427d855f1bba2022163c23304220f8c20a8f4103220ecc17f82bd00464f7c4b141ab82b600d4068834d0356311c5f484410d564e5213ecf450765056e0ad86cb250e08cc01a815b0d961c441a9834d0da20d0c36b85cb042203445a4827d07a60b1c439858b0dca253a163c211219a153213ec5cb07c6105439483150cce1c1c42b885d0e7e1aa413e884d189213ec642415b8b9608cc01a821101a2056c50585f1058e101446d88730dca352c37285cb15ae23044618a9b15623c7c27f85010e0a0cec42b8855082a208441990f30f8a0f2c2e985570e35236e1198e0f14160b1c46d90cd190608441e1833b139e1052202c2330422101246dc8150dca4f7c10883c311ca41cc19d8191082a1c141e583df10aa43cc38d857513961d4240ac3c316c510161ee9192858f08cc9ef821107c60b1c1d984150d8a0cac20287b380460af22f8c03502b6282c119821101a217c47cc83d30f6643342c547b394163e641e98edd0f661f241e18b388f670f0c59e454d87862df42a68b8087a7172c1e98ad715c2230454d8ab1049221ca33ac3dd28310f4e1e183d316bd17c6119803527be084406889b107c60ecc20a82a5040a0bfc15e8707046a08ac42b883322ae199c396858d06723ec20adc233006a0844147815a858f08cc9ef821113620f8c1d9841506561ad415e87510046459a147c3a125ed056e0ad8035058e08cc10880d1102a0a3c0d5858b12ba13ec3748f768b172bf42a68b00851f2054163823304220a3c0d590cd17a62f542a6cd550a9a0f2c3d9428f902a1ba40d5858b0dd20b1c2e5828f0e0226444e1854d10ae19ac2f8428f8dd208cc9ef8211128a334489d870522860a3c42a819107960f7c8798674902b2b5416381ab102a2ee43e48bbc8ceb2a9438d41ab91b608ca0add057006b056c1a690b10356056c1a9834d0686034433a8035077a172c1df8a9f152e13ec484403582b6034436b8233164a1bfc01a46758356056c1a9834d06861b5c06886ff046619d459280348ceb26dc33a84fb0786172c59589098dd2512a0d5cb1902b7056c0d58993216106ae484815b01a2259c4b489bb0466264c3e790af09de3bf437287050cba13ec42b81ab0ff615d412580d3202d26ee1df896982b6259c3e78a8f01a2056c48489931dfa1b9438283c316f2215a4b3c15b13263f1a484c15b01a224244c989b107a23e9c4b483bf138e259c119496993760f444b489b7955e2a624b4c9b107a23e9c11983c312cf3e944b4490982b6264c48483d102b603444c985cb136e2b5c4b38a9a93771be41f88ee6936f056c4c98de292d34a1c32e86c511a225a24c9c6e1250d24266fd8b5c87a71f245b1415b87a6056c48489b715220ef41df90cd153d259e41c8f1f1be62ac2484c0d107a6056c4849099151e0f0c8668b4292132cfc5fc8ac1048214421e9c15b01a206641e883b50796) (q (ReplayFast.packedGroup 6 0x523a1bac6dd25f109b61ef92808357026c19982e28227313429d89e4804b2fbc29e89b48047007c2988025004501b6335914c804b08cc10885bf156e1714274806d0049032e1f1807b882a0a7420940258b3e066450581bd0d96493a011c01f0a6208cc01283531f4e383c065807b0cba13bc94385c50b7a1b141078209022606cc1dc8def076a0814011927d02d61ae414e838e80f7007c298802500f606ac13683751cbe007c65486e506a614c40a6836d0a5e08e41a1c43b272909b600f8531004a06ac03d8375068609b41ab4375803e14c40128375073e3f2a1bac1ab004a0d0e1a989ac8357007c01281ab2162007c01281ab0a6201ec1a182dd04db0f0c1364343803e00940d58fcb0a620e7a0d5c53100f606ac1ba82dc81970d4c1198199019645641dc8def076a13a40118e82819706641dc8def01960adc4f9415b82b6311a0d5c531269e3ffa03dc3531f4e08cc76483f1286a26c41858634804b007c2988233004a197427792870b8a16f436582090f9e01ec5f281b3022712ac8ee8483224d01ee11992870d961f3c104820f0d8a13bc32e88d10b1a339403d81b30955009600f8531004a044c1d681ab06862bd457786e50a62172c1e98703171e215421d852709f21ce41a28ab28687007c298802502260eb40d5834287a72a645548a97079e1d021e8c54513350eb61d6802505ba007a1d6c025003e044c1bac2490a7215144ea87c913a1044e089834306af15144c543438a8a0d0a1a4c02713d10d0e1e1899c822714c41a6811301a10b7629c8ad4849314e462340d18a7200d62a289c4804b00d40128fca819708cc7db82090b850096012801f068609245778531001e2bd406886d7124a149c22280cb05b90346119922906921b6c1d6819101a2203c2cf823501b214bc1fd862708760ecc8a88b0884930d0c01a801f04923e021a4c503118212642934343806a06ee1e18f8a804b009400f8531001e092456a81130dae149c46582dc804b00d40128fca80f70ed46f785570771009600f8531004a01ec9c3815b8a76277a03dc00f02261b5c293870505b9009600f8531046600d4914815b1dc2003c01286d706b241f459283c316ca13ec03d85c50946146c0e0407b89f6172c10489e90be20fcc8b483b70b4a199c0c481b30aea01ec85c855f08f2202425487eb1c09056e29881130dae0d5c49285270786111400788eb1ebd009637886db07a200942f3907e806b007c0ad803503750b1e29d8a04837714c416382c3046606ec274834d0dc248a489283ad0b7e06442cf42c7869a08cc11a836b074a0b0e625853b13c5092629d898a837708cc2e2834d0466082411a8be506da06640dd80d90b3e16f20ddc3fb01474b5496c403582b63ffc370834d004a0f44378882320fd00961e88e0f1f4e08cc367802520fd007e119801f042219d41198035003e084436f871103764a1c05182c7058601b46fa85cb1e1e1b9487f82410b162acc57888c504910b0e943806d16da2a74136cb730f922dba036c233001e01b4368826c8377140c5a440a3806a007c0dd80a284db08cc9ef82111e820f8c7948729032210542c68305124d06ee11981bb0a8e3eaa051c035003e0b1c05181bb84661b7c38882110b8a16fc24f84a3156e149c0de86d70a06203c1f186aa814708cc2a38b7080db4f7c10883e313620f4c20a83b30b1a0ce490e401f858e00d400f86ff00da1b5c1ab8353014614a4293814b075209840dd900f04821c6c1de88be83770b1c0368357006a1b5c05185290296098400f86ff06a60ea4293900f0e36022c04388bd20ba0b2476b40a3806a1b7c94389d7014601b400f82c706a6246442a90f316da2d045b78b73185e2cba051c035046601b4368801f058e028c00784ff05861cac39485250b6a199c4b088330a9a31d2051c23306a61b440078f8f09fe0b0c380872b0e52149442b85b50cce20cc2a68b6c80db00d4a3b801f058e00d403680a3068609b485890d50e0e215c410940d0876149c3678ee7079606ea1a1c035003e01b405182c72162172c383826510ae0904410940d08760d0c2934113801e1012051c06d003e0b1c01a811304da42c46d688571042503421d80a30a4d09b677f840482270b1c85885cb00da3e9c00f86ff058e00d400784051232215c42a8821106643cca06843b0a4e14bc27c814b1f1e0ea438e90e9109a2dcc7c1822102263c943178275206e0dd413683490f4d10167d3823313621aac1f985f080db007c163806d21620ef42e5826504822b0a1a1c4f91e3e2aca036c343006a007c163806d216237cc6d688571042503421d852d01471b3c77383cb1df101b616390b1003e00d41638343080a3e3c38088571042503421d852d0a0a1d1436f83ad032201b405188b903820ecc8ef83fb0d7a12a2036c6df075a064428286d304663e3c38088571042503421d93e30472172c419800f0dfe0ea47d390e9086e0ecc03682a5056e18ec2bf847909520274025888c886f1ff41fd830d01b23ec2202c0350686007c1638f8f0e02215c410940d087614b43678833001e10141d98729054a199c8ab4343803e00d437f83430a42052c36f800f0f6618ba1a1c2c72162007c37f82c7006a08cc1d4874502963e9c2e58343119a064421b84f1222a003c2bf826504721f541d9820510f5233636f83ac8687) (ReplayFast.packedGroup 6 0x33e61508e948837180c20d84c308a533ce30793d099d3026c0e04ce799ce39a423390c499cf117c2318e7c939314e42a2853f13912d3e1b4917700b2054a506cb4f1e01150e7ee8dff02fa3d4a164c54305920b0475545439d4e0b147ae45338a8614ca503cce719d2283409a8a0699d304bc0988a9a99cf26244b78137130933962c692a0985f30bc6d14cdd898a1d7a66dc05302b11d163a282e4979f015c5e74cd38852113252fc19b0ba128be1dc81e3076525ee4bd8a5f026a28ba323c6d50c8e0ee22cdc59b0192036a667c031089933360a68f50999702340459266996f198465b4cc1872e45da65bc449111532ce043808b25051d1600b80290e89323607887ae8e8b0cc413040c9819a032404680890e89321e7eb81791ef531d663a8c871b5e0b046da4c87858a0b247094c85811602241f883ba9907022c0449320907b20f4912888e98eb36cc70882cd1c6131ae99792010955045622481151289306660c940c98d3315c1598fb498af00cc0ce8f6a8b0f12142c3856c98ab198c98c4c53811602349294c4fa3f220ba61fc4671ab130ee243864a986f187c3174c338db61b7c2a74c2f88ce366a611c5692235308607580e91aed2f060cc8e34977f0ccc5e04035806a2efc09a85390db6278a5dfc539177d00d636d86df006a312a60dc35f1cd5305e10885be982b0ad49a24bf588de11c46c84bf184462f9e176826a97bb0a5c68b4bdb83a601d23e7c6c70e1e1f3a5ebcbd71b1e35f423482a11a352f5e230846f1afe0a8468e4bd58db61b7c7d74bd38dc21b6c36f8fb90dba14cc1208c9a97a314e429f8c5a979f1b7436f912e977f1b6c370853b134d28d6532813514692ef61de8b9889ff13fc4f24bb98df60e4a5dbc6590bba19325dac5cf0cd23f325d9c3a11dbd23161d188c4975f077c0ec8730918b0f8c864890b118a45a25d6c3a7259123164628f4c9757026c1734565862a204221ac4350aca12425d2c6df0c6b0e2c1c781e70c6a05aa5d0c3e308212e760749202931f0f0c4c748bf89b222fa5cbc48d0fd11f260f287c8971b01845c64b9381d203b40788e06971b018c0338dec9713100417790ea967f2cfc9014b8780b6149a5c2c66b0c6d2de632c82b5076e0ecc36a812508ee19425aec4d916992d3e5bc8b4f16b91eee3d187a50f321eec90b4b7f823204742b74b79835a2d725b2c1410d3613643954b3d8992116a1f5c3eb0e550f960f48b3d0b3e0f94a1a4b5d9d7a068c75b4b4f83523e8a4dbc9b70d591e7e3cf875a969b0c4434e4b4b9e12060c0bc8f8296932d240c181791ef12d266f3817b1c91058e0888162968717dc56f4b3fa40a0c6a59ec1e902dd2cbe04180811d691e4e3c387928f5f089416087ae964f05cc74a4b2594fa25ec0fd8a4e964701340ab4b1d80324452005c00b163300444314b17898a12e42d5467b898a19ea1bfc06300ca0dfa585c04b05452bf632f82e095f712342b94aef8b1215ba575c26d25b248742084adf80ba098256bc34d0db12b3e0a69176958b388c28e45438a86263c29a89888a87150c29e8ad88fab1b843ea4ac18cae48a255bc66d156d210e35388430bd50f560eb84b707a919fe6db867f0c9523ce39f85eb11e6117c35349699a821aa41e58968957f123c2b64ab98742238a55bd33f156e20841e5884121412ade6a091d7267d2abe1ca917693670e5494e482581e212dc8c748118b96204441289b30bd92a9e19a8414954b017438e4a99876a1b2c1db808b0e22195c332915e85730ae4157823295230764044810323652a3e0da819e94ef075403a4a0b81fe01a40f5922a93d304340e2818c93cf07540b349d78c9216a24e8c67d0c99273e81b83772119272e2ee89629147066445149c78da21b3c963426784ce18224e1cf851fbe39624ddc65d14f126de9bf87029367455c11c82a505c126b636f86d90a420db24b4c3150821259e4b182b51b89258e32c92dc92bb19746e940b782e602da4a7c0a724d92516330930e883f07ac20f44e381c6138a497c657280122160708884924f045c441409181be0242492c06521251e9e30193c1238a09ba001c7a70e9a01dc001826a86670ccc19180da92330f8c20a83331e81245636f89138a9e3612484c6f70d2a1ca247ec35106d523ae2c785c091cb040c8f248e384a644aa46dcd8521f1235e394830b10020edc092819e91a3084c1f548cd8d0a4b92465c3eb0e521cac20988c5882222fe18293aa87d70fac1f480da917b084c20a48b98b121702453c09b1b75223606a80d70d39222e043808d095921ee044808d0ae50e361c682810725208e3c38748828b3d540a28032901f07040de811926d9202602d81568fff387c64347eb8b161ae23eac34b26b91f3e340864c8e3b023438e47c983d60ed23d9c7b320b23b4c164900c8f671ecc16082cd1d9d1ece76282c520111d162ce85708e83010c445471d885200ca38dc33505cd1c161c790df07151af60618aa68d430c4435046ab93ce321a0c9c1930add05160a281951e9119d629f8f568c6b0e3c09186d88be3050c01945e7869e0d440194533961614cc571458b818a031c350400180ca00022abc0251819153605384aa8a37423483884011fb913fe49789d8894714cc7fb44378236047436c44058dca1ffa1aac35507150f4e04d81bc875b1b9c651439f914e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f433b8b190d3e1a8c000811f02420be474b869d19ba3a74013802101b6037474480ad02120e1c1dc83fb07fa4574749831f0f721e1c44787a0963334a408f812102461a7466e8e9d0bf6186458c8e9a99bb19241dc469d817a19dc69492870d392c660138021000219dc06d80dd05f23a5c1428e8f023e3a2405684bb084b10940e28ddd1d15109604087bd06e2483a05ec0270042000433b80db01ba0be474b82851d1e019408f8e890102048c09080ad021200bc69487210e4a1b6475181d1084a3a7425e80bc884b191421240bd817a1e2c44746778cee0be474b800101d63a7c2648e9b19f236a407480e71d263a2c20591df08d23a8233bc2f91d2e19dc74a83831a9519de00c8b19099e131c74d8e9f018e19da58cc11f1d12020405684b1050a3a3c03280bd0f16031c08480191d3a223c75184d509963a6c74f867788ce44546d44481839e02b4084802f0452371c6ce818f09761e8c2aa8e9d23a6124431882ac884b15bc24843d9a8723a6a1c2c021004e000406e80eb01b6133474f42fb9632114a17cc11f079604841da42f38972130c74f91051d350a161c2827f800205ba056c2e905e63a9401680ad050a184c13f4285815a0a1474982ef0ced0bce70a80ac8163223c74e40ad815a0ba4084802f00320084013802d00023a3c17d82f905da0bcc7528e971d263a441ec8e9f0162222406d80691d1636a47aa83af1d12120415e8425064a3a349ad869b1d463374091850b1d0e12440bc8e9d2406208c4474cdd9a5218643e6c4671d35120674782f31d220be474b83af01620bec752800109021e8675187178e4a1c5c285859e89033a3c1798e9105f63a943248e9d0c620be474b83af1d1202ec084802f0ab2223c3c787f1090210841188e9a81633a3c17d8ea509a63a7426b8e9b08421364751802105e63a441768e9305f23a5c05d80b5016204240178019004e3d541d78e890ab2223c3c4878f0fe2120431884251d1a088c39a803b108d0f6617d8ea5000213346f843818972130c25f8e9f1d363a74046883a85031c4c74581c706e2037405f8e93000201c40bc81071d2a0e0474b8e2108020f643e6874b050238aa26ec30523c910368cb84dc80031e840008e9f081a3a6c06b87bf88da388a3d0cda9081a3a6c06b80c308aa1e4600e911481d703ac423467b85422c9a206c00106fb3a7c100c467108d069e26082011d3500064238d551d1e01940e181a71d2e07740f181eb1c763a2c7448ea301ce02040008e9b04023a5414e92991d263a64176803d2335080626284bd1be500060d38e9703c63a2404081dd1d16039c0f58ea303ce3a1c8fe8e3b1aaa3a3c0e184c100e600048988e930e9a480c72941a784e2069c2068e8703b63a2c07381e11d1202040f48ea30386035c06184010402080c2d084f71aaa3a3c17c806503861a8c358884b1d4a33743db4201834e103474381db1d16039c0f08e89010207a47518d551d1e0be403281c30f221e5c3af8003098217ec7188e9a834f103474381db1d16039c0f08e89010207a47518d551d1e0be403281c301ae030c1be867b1d4a3a5435884f70e16168471b8e9b098202f43cb829d1d2610040d38200881b035c061840d06fa19ec0bc8ea5248e3a2a206cd551d1e0ddc17c840d0f7e3a2c073887f0f42391a729c2931d1910363bd91971aaa3a3c1bb81c3293610340748e479d1a0a4c7494e3b83ba079c74581791d0d38c625e932f1d3936fe6df8e9c9c5f03a4423ccf91b511efe0ed81d91d0e46a474446778cee3a5a1bec37d0cf73a849bc818303b63a2a1becdaf06fa3a2c0ed81d903ba3a1c7448e971aaa3a54747829d1c5e211a1bece9506fa16061458e8e86fb035c6d781791d0e3a5438580e7038601840f38e9705fa07847448081017a1efc3b387cb03d23a8c38a8e310cf618c47518e890386035c2a8854f0b420df42c085591d3a124421485050a5938de91784550a9e38d6218852c9c6317ec301845b1d3536be26184bf1b5d384e7098da89c5f03a47494e1585e23852715d2031d190a161428e949c4748bc74c4e2185de0bf47498ea5020a133490c4e1f8966107423e4e15850e3a4a709c2891d2909c6749800d853a3a52004c1d300c60ddc004876323c21e9400682708013001c004945c9b671a9407882e9061a0c247478e911b663a346ce91391b951de6174830106063a3c74b822906ee09c43bc942c9c17382c1014e1188ce3a7a707c40710f1382e0bc81709c0f0bac9b9471783d61c943248716863b1a9418e4e059d2a0a04746406980d203f406d4dff88ce11a474f85b51d4137ee0e482ef0ebd37d625a84b309723a6c6f9ce9d1d4a18449974df185da0bcc749921f1d2136be6d78e9a9bdb10cc882442f885e44126f3c42d26bd378e1608e909bbb374c9ba417182e23a1a505c4c114163a8a6eac019222d374e233845f1b52496c74c4dcb85820c721c2c3851d2910d626884348cef0e0474a42d187561c4c063830905a210941a086310d1e1a8c33b8ea49b8f020c7dd4db388ce36ca6dfc4931d31282e25d84b51d3a3a7c0468a0a9b77020c0408e911b6b0ebc744467985da01944318767231a088411487cb057e3a4433c83af0c620eac6f74db39b520a5474a4db1a2523a6a6d7d1291d3936b61408e949aab0a2c74a4d4b838605ba6a1c0151d35) (ReplayFast.packedGroup 6 0x46c49bc92430b6e065c2cb42799c2609bc74d846704f10a6e2688c2284f3005475181cf017a3a1c010802700023a7c95784cb1d16036c0e380ff1b5205e41378e9b017a3a1c0568109236202142318dbe839f0084013800101ba03ac06d84cb1d3d005600a818f9aaa3a3a00ac2791d160054749826f1d36073c7528603017a3a1c0568e950536039c0c7429b83aa002a13cc1cf1d4a005474980111d1202f47438109032a09e41818e9706ee0f6c91e89e684f30054749810104de3a6c0e78ea50c0602f4743800104f20b441bb8e971d2a101c10a427984de3a6c0e78ea50c0602f474381d5015a002a0e7c0151d2602f474381d500223a24056810900020c141c2806923c2073c1bb8e8b1d2e102c0808195042901a60088e89005e01a20e7c0151d260c141c280bd1d0e07540568109236205e4593818f853636a200ac015108d02c6301800a802b38bc05e8e8703aa09bc74d80111d1202b4017800b0c063a9400a8069810602147488e9d09a619240ce8490802b02f474380ad03aa3a540088e89024a04248d891e102f24de41b883771d161c2c74b840906f1002e3f2800b08a500461378e9b017a3a1c03180ad010207346aa8e8f00d23a4c0588e2f0bf6004475184c10ed21f9c17d4011839e3a5c013802104f20044752818904de3a6c01780190e4a005425d84b51d3a3a7c35889d705e500560088ea5039e3a5c392802700d23a4c00a8021000238bc13c80db017a3a1c0e6808100c602b408487610f0e063c2aa86bc839f01a47498d551d1e02f47438377039d01a60088ea5017a3a1c040826f1d3602b4010802700020c141c2827901b601a408081051b523a2c74f8179096a4efa13cc0111d4a09bc13c8e9a81630044752826f1d3602c413cc4cd06f902c60c4802f0032008401382f3017a3a1c000818900223a94749801504f2355474783771d2e0c7c75180270042036c71781cd015a020403182f90ed21f4c3b08787021200bc05887130b0a15542ac8e9d0c921242058c58b0c9202c218fc0270042036c0178019286e3d5438b83b885f302f47438d551d1e09e41bb8e971d2600540088ea5031209bc74d802f0032008401380010962130425d80db1d463a74a1b864905e73d541dc42799d2600546aa8e8f04de3a6c05e8e870042009c00081cf1d2e09e425884b51416036c9ba8da910623a2a13cce931c5e09e20e7c0151c5e3554747827904de3a6c05e8e870042009c00084b1096a036c74f80ff26ea36a443f8e8a802b38bc0088ea51aaa3a3c05e8e87039a09bc74d80ad021200bc00080d906220c2c74b8e9106ee073c13c818f098212ec2aa8ea31d3a1244348859e8023355474780bd1d0e07341378e9b015a180c2618011002a3a4c71782f906ee0bcc74b4015802209bc74d8d551d1e180c05e8e8705fe1de4748401184de3a6c6aa8e8f0c06042401080270002004406e80eb01b63a7c26584c71d4620f474e401184de3a6c2618d551d1e180c05e8e87039a020403180ad0ece1da48cb87e7002a004422942f984de3a6c26180bd1d0e073405680811aaa3a3c30187bc85a309bc74d80bd1d0e042401080270002037407580db1d3e132c2638ea311563a72156c4cb0b6a165a13cc0bd1d0e02040e68109015a4782137c27904de185c747426f817a3a1c017826f03aa497c751426f805e009c05e8e8704de0ddc74b80ad04f217ec15682f306e2000474a82f91d26101c41d8e9f01d60fec0318dc71d220ebc744808110c61d9c11187cb1d1a0b4422a42f985f2135c93b42f9815a38bc15682790bf6371c74880bd1d0e09bc1bb8e971d4a0be433c80811b690be6752802f0d4a441474f42f386060c247498e911c5e371a156c02f09621152142ce9726ce3a4213fc0bd1d0e0084013800124fe041474b921906ee3a3a13cc02f08b109be017845924ee135475180bd1d0e12c40ea84c91d3e03ac05684cf1d3a02140318767232e17ec30b826f1d1d073e3c487a504520ddc13440bd805e09e475282f307b202f413c8ea5061e3a3c0e7830b1d2246441b8827e839f02f413c8ea5061e3a3c032811f1d120c2c7488229060a3a4c71781cf01b202040568109005e1e8c3d291d30f0e1d8c156818f097618c414242f3817a09e4752830f1d1e0c2c7488229060a3a4c71783111d2e036408f8e89024604840568d290bf6186474d84810f1a09aa13cc0bd04f23a4c17f83011d223a3c17987a305f217ec6ce42f985e61e8c05e82791d260c0474782ff1d2208a46a180bd01b2115a179c11f1d1202f413c8e9305fe3a441808e8f0452073c06c80ad021200bc8e98787055a063c3188633050b15542488e9c84f30bcc74d82851d1e02f406c802f04f21172179c2851d1e33e46d48061023e3a2405e830d1d2e0c1c7488e2f018a042400084c305ea068417983fd0802085474542f39c5e1ebc7024285805e0bcc71781cf023e3a2404080ad017a0364017800108aa3a6c30187bd06e205ba0e7c0bd01b2031408f8e89024604840178021004e00040e881c5039e3a8c7458e9724fa33e46d482851d36119c23484631d3e3a8474c91df092615cc1f242859a52214a05ec02f0cee02f422a8e9a817b02f475280270042000433b80db01ba0be474b82851d1e047c74480ad0c06130c21240bd823e048c0908d290d3a02f432386d8817b)) (q (ReplayFast.packedGroup 6 0xbce6618639197909760a4825c85a3197c12a89a28537052498a42898cfa1ca2142c68124f50a06225852c84ff094c5dd42798cca0b9a12ec25d262909c61388131026a28ca138ca63025e2d7a137c08d09a24ea2134c1e5182508a619a84108403339c2368e7083e317742eb862e839f28b41438410834f172442141979696150a0c7c35102864c5a0c6c6690d4d060e33185f882e311e44a741678cb20ad4328413d925e111401985e505760492093c14f0d064c52092c48d252903ae12e814f06d902e60fa83171fa23f543198fc88163195c3328232815f0764a3081191c9501be332854c802b0c449d7401182322a3a002c4b701ca15640c6878f0f161fc43ac847b000a024a004c0ef2535001e20e936a8007050434f84d30ca100060c78e9500020bb414e8e928003001c00480011bea4dd2000c00919f20004003810700063a740588db0800700547438cf9097e12f4001400180de002405c80151d0e001c06e80c519f236a4000810502020e0474f8e8b1d4a12dc00881791d463a3c74a8e0f29363a5a037c00906e201bc7478df5002a3a1c0038cf91b523a7c9ba81051d1620c4749406f81623a6c00892231d3d00460588e9b096e12e47518ea50c3a49ba001cea500063a8a004c18f19f236a40578e8d0446001c06e806f00221d1c8d3826901d61eb40048e931c0e3a4413580151d0e36ec1d78925039a3a22075c0af1d1a088c0088747234e09a4037800701ba33e46d4806101d636ec3af4011815e3a3467c8da900760054743800701ba031c0088076815f0a5c74a400980de36ec00a8e87000e040474581c7020a3a7c06e80c719f236a4030919b007a0022037c06f031d02b62db829a80df00547438e9703a6001c06e8cf91b52526c00a8e87000e031c67c8da9002305e4745937508da002674c922f0f99001e0568e9b0012001c26a80111d45001e0038e9f015a3a6c67c87bf1b5100260038e9f19f236a4004846d1d3100260568e9b084e02b474d8455000e3a7c09280ad1d3609c46aa8e8f1c5e135c2678ea51d3a1a9404284590bf6002433c8e96800f001c0568e9b015e049c74e8ea5015a3a6c264800100de059c09e93671d2218cc6aa8e8f045209c417683911b39059e0938e9d010a02b474d84c9024a01bc1388d551d1e0bb4717800102ce371c004828482cf02b474d80af8bf62cf2004c12504e2355474782ed1c5e002400080af0f7904f674b84c90002075c0e48ea31d1649bc88885b922961672093c0ad1b6104966d78ea5015a3a6c05ec611274502c605c80b0815b002400080bd06e205c405880bd015a3a5c67c8da9000207540e38ea31d163a546ff948281d70dc4004800102be05c205ec2011d3e33e46d482711aaa3a3c17680071d4a118c74c87a709263a72058c2711aaa3a3c1768e2f017a3a9426180b0817b08040038e9e815f0ddc05740ad83a63a1c1b88d4a80d30bac6e5401183aa0054743400d8bae17e2003c00d1d263a54008828b1d1e0a5c07f8da91d1a01a474580ad05da38bc004800102d63a1c0bc884f2406001c30240af82d63a1a056c009034e3a8c00191fb1d0d004674a8581001a3a4c74a80691d1638bc358806505da0a8414b8da91d1a00ec11180af1d42060c90187470e9e1eb48d3873b04d602b42fd8e972422381c7518e910022160c74e40af85da01a474586b1099a13dc2da8ea3034e0054743887f109e36ec74b40ad830644741e381fc80d302ac0348ea08157040c35884cd248901a667c8da9099a11bc2348e991d3618442cc4021884e08c200ac009000205aa008c1cb2779002e08284dc8007003c005800100060c14916400b801200a400b802b011a3a7425d8e9b0c2250ea001ce8b1b523a4c00584b10002036c0018e8f002200541408021257e184c34f4021896200042ce40159d2e10046d48179015e02ec6d68e8d0c262cfc8738de280233a2c6d480031d1e12c4000800b0e4a167400092bf0c264842001c00b02f202bc05c80bb00120004418887f06e23a5c43c83fd0022168495f8e0b24221e5c2fd800280231c94258859c80170c3c1888e8f10fe3a5a004c0011a52009c010802f017a3a1c1378e9b00223a240928127001212c426184c1097612d47528ea31d3a3a7c2b484910c8a1b6438f910903e23a2c2bf830f060a0c447478e931d2e33e443f8da88013004474480bd1d0e02b40848021004e000400a8ea30012002c752806909b2036c0558e9f26ea48c407f8e8b1d2636a40bc813c8157002400a8ea300163a9403481cf04de3a6c05e8e87015a04240558e8b038e119c8d8867b1b5102ae1378dd31d35002e1378e9b032e3a3c30180151d4600240e780bd1d0e02b401080270016071c7458cf9255e38446d44009832e3a3c1378e9b017a3a1c05680ab04f23a9430180091d2e0c0c1848e931d2236cc6ce8e9f0f561f9c9e0841b1b7d02ae06c81971d1e0054751826f1d3602f47438109015603ac7178e9f1d2609fc18282ff02ce3a94748877b0c06103213cc1971d1e02f474380ad02120c441858e971d22074c1bb9226832f09e41838e91010602b41808e931c5e02f47438063061a3a5c0e987630eee04240cb8e8b236220dc59382891b51065e67c8da904f20c047498e2f017a3a1c1868e9703a60c1c748808301b2031400a8ea300223a2405681090002) (q (ReplayFast.packedGroup 6 0x9be007826e9273003c49c42d9801e0b621c8c00f07210a1600782849be3003c8da4de7801e379a552c00f1549002e007800a802b003c00a4bbf801e2efa634c00f18d1315e0078c569bd7003c977459b801e166a193c00f064d0fae00783ea906f003c41b4de3801e3ed2199c00f0665239600788e49523003c5484aeb801e2baa466c00f119922fe00788be828b003c0a2471d801e1c72136c00f04d9218600788608bcf003c2f3457f801e15fa276c00f09d923a600788e89bbb003c7aa4dd3801e3daa6e5c00f1ce50c6600783189b8f003ca044dc5801e4d9a6dfc00f271122260078888864b003c1924dbb801e4aca6dbc00f25c536d600792e69b67003c93e4db1801e49fa6d7c00f22b9036e00780da8067003c0194dad801e43a26d4c34d07ea1f244854d9d833237926aacbb512c5352e2c492fe9a8743e48e780228f7f19f42c48b610c8a1f4436787bf075e2bba0dfc00f014e4d0ca42894f152206fa69dc2a5062a4fe222ec6f908b934a6053894f037e11e477b445d801e0f9c22e4cf98cca029c17245658e7e15943544ce7801e339495f8e28872b003c37c8394919746fc20b43db801e232c19c83da8c7f18fc3884cdd8dba473a66cc00f15f6067497f848d0ca60ebc212864f24fa13cc661c099095532f615a8dc502cd04f6007813d089624ba451c8a31181049609283af15f5321e26c859c824b195c24681250c9e17749084c37a5fe1b4c6094c2383322bea60fc1292629304e2468125075e15c255fc00f0a162afc01946458b121b4c366856d0c8a2d825e6c6f10a8e26825dac00f219d2686007858927c226845b04b958d12272a5b0c5890e4d1f8612e87e087ff003c1ff426984d2192a4ddcf290d8a1b3c2b689bb0e212d762c485be8fc3003c3f092fd0566142a5a8c68928212d2e33084ae967f07640d88214965f111429345f1801e05242f84b2782a6518212fc25f05cd2c6632b930c904b1cfc41286a6954715d460b418595460db20afc15f1f0a072c0c24aff88c63fd257ec14d0a592aa63348bde95471b5c2964a8f84a64b82541c6e70cd2194213cc0a704f1273e4e78f8294ff053453bc52d0dae0daa51ac4db136d28b62e48fda87a708341e94a0b8dae142c15d83b893732d444dc8aa293df286c1e28aa889030f8c7b1848093d30a0c61b49e787e20a224ebcaa10a6a2a6a4e8c0891a752736041807f010a3b324d3c6d90a17142c2848032934b42ac3529070934712d425c84b321a1268639585bf0c3216f2160c70310ae20cc32882c10c6d1ebe37386691cda2604735865110ba1ebc39f80f10d4d26063738bb492ff059c269896292f7208499f48238f82208c03b4961856a48da34bc08b0d2d24f606180d709ed24961f183b291af034c97448d18b125042138c27112fe04dc4d248c5976226bc29e8bca80ef00e4073817f00ed22b608284f68bf3180c2fc43db8822234420b4395a8160f9c1ca83da91571b5c282850711d24b82060c4ab0182129a447c6f90b121caa43fc3d90c3d218e29a93d8909f1a249554847950614d4533484380ba46aa127c24f04aa00ca097c843146a04c40978b609087274c4c08137134d07de0fb8c1f14fe07d44f7483f8dd21b945e6483d877a2db230cc1030c311c5e8e7871690770f8c7b148379906231233fc6530cfd008e2f48022803f17a400f4831897651ea3f2c72516b91f4e19a8afc8f9b134c4eb47cb82ee29da3e0c1a313d11efe32989d08e37197c38d47bd80fe2cba3ddc3f311ad1ee607191b8875b1b941d642c381a20b0a3d3c59311591e8632e8db68f1b109c71a478ba2524a6425542698ad209a23c3c15102aa016c99a4163839a058a3bcc1e326cd08061008ce708d211942308e66840308043bc846f08d639ba3bcd0bb08e2398a100c20121791da6a37909a83ef1da40fb81fb14a11da649e89bc8ecf37ac3834717a1f208ca2b3c6d70d9e3ca42b3913e88bb0e6c22e47138672083420b43b18cca0ec466c8f548e17164495046c1a806258234ec1df247119ee2a385288cf34d04980467784ee09ec34d4651a7021c0a323c4fb27b2157c0948b9487270e4c44083b48bab17544a2461388be184a31cc43b2121187633292a28c33133400a46138b92181a100c20121a518162c48eac80af113402b84aa8c07180c67e86711a01180e335866d19f517e667f8d050cd2340a2f2cc871c9916667f08f8702f2396a2c2c223059a038c02087ba8b03313429e89e48a9b19ac57f940c894720fc35341a78cda069a164c4a31ffa3102047c08f05923aa22a1c1010439137615d823689af06646f744cf9f863d9c0bc8e2487f7078c1fd439987324a72263c3a306d21b4438644b1847239aa240c3e308bb0f6c794400d8caa003222bc1250da62bea212d0cf24cd106e19c8416881b07ac39281bd09b206642cf417b82f205ec6e04409838e07fa1f2c6f70b1a1a4c39343db8826104445f8728800f12fc003408f811e0b247ad82cd1edd0f6621984548037006c0168152872305240a182d8870f016c938438592f60e14098813713410e164e6812f16b50e0602b927086fb19ac8ab43798dee1caa1a8c4bd26dd0c7e1d2933a83074bbc12f8182861f04640cf430d8ca619641a0430b8cae5232183c6c521f10c062f2812485f7196415a82e485f320843e086c10bd9) (ReplayFast.packedGroup 6 0x4a4a01870710be206c3c08c41138a07ec2d9846d030d14f6a018c4681d71c1c42b862101d63a7c29e940317dd14f61e0940314b103ae31081850a7a30240758c048a7b18840c283c114de29ac075cc8304a60d3407593ff05b21b8470286d90dc61bfc60c843b1e95061629e81850a62034434685d58d320fbe2a289b4830b14f43108185004643021bed315052e51820c2c6210a7a2b2429e86e1250e20b42e8818507de0d3437f86991e9e1c044c8837d0472295c98a8dff1ce237bc08c8ea7033d06161a68c830a7a061445592e1029a254c8a1819511d106162ea853d0ba2061456445d584b617520c2c6e1250e20b41f7834d19061a647a78701183226441be843b0472295c0c2912b27fe1bdc1f28e711002053c16c83d90afe26b47554699877e0f0450743ef869a0e3e37d827b072e1a641c7838387de0e0a2e8c5d1159a0f1c52845d1877e0f0450c453d84a61b84641834d250e14f437b83e5100239c447780da8a7b094c895861d0c4214f413cc29d04f114f613f8253107e1c0c42a90f30a7a215c3fd931502520d346418bf7146a054c4628119154617441e59339150e39045fc83c114cd2fde64c940317ed2a8e53783c1181123be332809f11dd28d633280a500b60b9c2578315146923160a9802f02322dfc5518c688b0328bc62c453d907e1bfc29e8581118a092473b85569ccf1bdc7334aeb8b0e2baa755c2a10401399e16c8e669c43094412c83671c413aa629482c29d4f1bdc74e85890a9e0d3464181271cc2292416c4bff9c8e23a41b74387869a1b84938838704b24c52140c34f1c8e0a042f34bf997f20df45ff4ea587ea36fe1f98dbe9c5f38bc8954e7187ea1f241bc450787421b5c283850507fd08de15282369bc30f8c71445a39ce237842d14bf794c60f045fd4add95ba2fda74fca6b07823012694c2751d3d320621d8d28963f0f1c58f47e1a7b24c9492a8fce8b5b07ec2d685750fc2320462149398b120f94a08869512713a8e16c8e609d4305b492885070a513a7e15982369c0b38146d6453d989214f44f04e9d8dee2682512c3e306f1275e4eb83c7144a14d45154b31966214d45964e018cd633c2525ce01078a292a536ca6d180d38161598e049d372da474cc3bd180939069ec8c889c6f390464548238ab2208a0fcc19703f10b4605082d0968f2d1c71b4e9783363a542b886d70f913a560cd85729d27055452e8f349d23034c2b84e8f8f922f92741cf4d17422ebc90d4ad38dce3a0a52bcad314ad3a265658a17077e293a565c3c115953a1e744825904a23a1a746c3c316d93a2e00f8ed09d130da41b781490bcd3a1e2f885e706d52b4e1e08e8694af295c1e38ad29d0f0efc50f43fb869a44ac74383fb22853a1e1a6912b25aa0eca6ffc34f1bfd37f61e28dfc952f0f1c54b4e838dd22f1273fc3a10a9e19e273bc3cf2671176e4f78e770bb5028e06a83e1014528261e28a089cfb23a498a450b8b122d8428592b90ad90e36440838c917b10dc0a94333866622f2343c05500b207021fbc3f70d0e50d273ccdad0a4d39de1ad83c313dd39ce33187109ca719e47294e6f87860f141198a168bb70f1c5194413882616fc6d885c484bf198c12f45d98bb2176c7234bbb82320ed2592c5f1198127b612d8bba83f313fc85441f5964a07d40fc89ec9c0f13cc27580da87f31be41fc8e06959339bc5644e71877a168a737c3c1077e2852734c33102592a1e61683c1150d29b61e08a6c95970f1c56549ff87ba27fa733cdad0db1398e0618fe89cc31b7c28186d89cbf01342964e5d85660b821f6c3ed07de036a1c1c34b070605ac08b836a9c8f053c7234e5b8b3a07942b94381894e0e042554b87970e14a272cc0d30ad90f4629c83d0959329341e38ac89ca7055479a4e4d83d6036a725d40b09b217fa4a1c94316bd391e0a3803296b339fc5ac439386a60e4a71dc4d9177d1a4e34a869301b52cee1ee839b167538de75f8a4c968f0f041e28b46970729ec1e28b829c6b0f0c7dc4aeb99060d3489d83a12286066c575890f8426106a1bec85521e6215c419837d121e4ce2718c34d22760e84717c25922865184715c11902a531d632b92a2934b2694852433f84221b9419f85c50796136c8f48315136d305e64686a687ab1a9c17780f107a92a8e0f58be48fa33334455468d829a333445585288d1719ac2b2467984224f7c33c8c16867f2a8c43442898d161a3406d42698cfa194c14487d10da21b3413483b486270cfc8b5427784ee0c4a46bc7bf0b12235a047c08f02fa31d2714cb650e51282e50580ae89031bdc2404e238dae149a710cdad0a513856190832f01b5384e36f86d9217e147c2534e11818e035c10a4e0f83220cca705c20d040e446c34b8199076d381e2c7872a96932d247e94e0584ea511a43fc6d30dae21fa6ffc01b06d9238619f88e09b5f0f8c7b1833b082a084c10588cd0e521b1494348e19b5e23344704df587c63ce47944a798ace29e42b640af87c60e840578ba11e9a297c19c82169be73d8c193c339064d282e05789bb8b1226ea057c3e30ba20e840578f4c801f003c5054697801e1a5a4e8c00f13a1269e00789a68a17003c2854481801e1202455c00f1155093e007824e8c33003c30c4779801e1de233cc00f0cf10ec600783b08653003c1944425801e10920c1c00f0305)))) (q (q (ReplayFast.packedGroup 6 0x11cc28081ed0b7629bc6548bc713be325c64f81310dda19b422094030b92429c562882b231114061d18417052644aa239c3a313662abc1a586f512e2045c4ab4403986a0d3418f85d087df1af42e1438587e2223a194d1ad015213c42e242dfa7b2092c0948c8085a3197c04580870e8a0b8a138ccb3064a2eac06d4267a5a2140495d82f71ed1098e19486b884bb11cc5f74249877228bc187424780620cc4127865f1cb9063e140836a80bf091c02f8249048e063c4de805f0a6209741e0897c84bb1a3441e4247831e26bc12380d100bd091e123805f0baa09740c7824700be14c434683bf077a261212ec247031e261c02f8531078626643468184848f091c0c7825d078225d212ec6ff00be14c412e868d0585097602f8247031e097413185391335098e1de824684bb1ba436f83bd04ba39cc4cf425d8e06215c41985cb171e21cc87f4257877a2d5a123c3ef00bd063e2a2805e830f2ac49ec8ab48307063c12e93150c72060a078c1412155017e0789061030e098c0c380eb01e20b7c6238c9f192e110402f4187910e03c607881871202095c12382638cc64c3212bc24701d6061c16f8ad3178616bc5d8424da4961ae2123c1870dfe03c41d4870710ba1cfc12386210c52168c3108ad30c521c1c42e881304ae2f241318bc4848f03c4383885710420b7c0c38267281e2f0a0c3c0f105a20934075827104b6091c878885f0f02217439f88130dd20efc5788aed13164c542e78a830cd2063409484030c0e119c0c3424781e20f0412382d1049a03ac138838521e2215c3fd85d90cc6096c14e82e1054a29c44c08a6c870b1ba41c245d984b60dbc31c9326870b096c1c2829d031e097c05081830876307c6de438586de4c9c094843b1b7909c612680eb05a24c7a126c2d1048e03c4878885d0e7e204c37482df0dfe153c1d485d90c4209340aa8f3504e20e145548609140d09360788f3d05be1bfc2a780f1075217642f48257201e0afc0d086ff0752153c1de80a71dae010404b879f0499176616f86ff0a9e0ea412386e90bb23a2c16886ff0f3a18ba168c993048e1ba416f86ff0a9e0ea431485d905a23a2a2ecc5af1d250b4616f86ff0a9e0ea43148d8505a2492ca428cd300dd091e07890f110ba1cfc16f85d901d6091c4c985d981e243c442e873f10261ba416f86ff0a9e0ea42ec8c491156055434c8f350c5e0e1430488c491570b7c4558fc6918b2aa456a48ab85be03c437f83a90bb243c442e88130dd222ac310825712860ef41318b5a91570b7c8788857106620844628c428bb30b7c31489331886007c8788857106620844628b588b472f245e28aa915650c6e37b8b3484cf0ef4596424798923114554898115062b54152831504a646da078cba905be3d3c3808857104203c43108bef281e3012078c2df0dfe3d3c38088570a9e217439f881310422fbc603940f0b9e3014123835b04b618a4605818d0cd203c4303900f08ce0a8470e42479e9e1c0442b8821281e30142d18b410c520f0c2ec8ac281e3173c13389810cd22a0c0c68225058203c418d8e3d048d20b61e08a208fa31f4457e461387820efc4b745a39bb62d02133c5cf0ce6099a16fc61d05be22ac56985a31812303c380885710421f440a68f930a5a10eca068c048b4724dc32d882d0c26168c30e88ab15a61c0442e83bd0e7e2dbc5548a9c926f20b430e8e8b05bd20b616f88ab0dbe3e4c943931e8f5f0a5c98a45a38c26187416f88ab15a61c042d1885710421f440a68f930a5a10eca068b0e8c27187416f88ab21621f440a6852d0876184c7c9805f1621184e00f931504b633b2304c25704c5176660589811a762a0a16fc2df12e6182412d8115928a32dc2ec81148c130b7c455860913262b4c3d783c115963014380885d0e7e204c42b8821281a184c41647af926e293452787af14a524de569870110ba3a24538873f0cd22f7c50746098ba20b7e405893684c7173c4c0866915060a94304831505be098c585493798aa22ac98f41fb83f6314449b8c1c8c2719a4309818c85031b5c1404939a7c224e2189c65d062516162828952873b0bb42c241cf873a073a048c037012125c61a58b4e8f7703543dd41fd807607f20e8c0ed1bf500260e58008800b0744002413da7aa04f247ecf6318ad060e9f8818291d33d8c6f1479d87921a6431088fd0f3a23a474c48fd8e0e215c419882116da2da4462c5cb281a21cc9f148ab8c4222ac1e487070d32231474d4873887608e443948e98e0e231642b88331042172ca0693e3087608e400f887399f221cc4a748ab8792221e5b6879d877a302234cc3c90d32055437f83a90a9e3cd43108a5d23e21c1c42b8821281e24ca0fdca4d12f207ec53d4699879218744b945ad910e395a0b6d25111fa05b21e4c3c901d60e8437f94610b5a08cc0a68e7e8b5b03ac64183c91c620e84a30834d2256450c051830f0a0e04641ff86ff15d614f62a88b2e87932ae4075418592e20f1c4c340eb81d60614122c23302e31a6456183c7148d03ae0c286750c420afc1ad870710ae208441980eb034214f46028c09079250349f1879d08760124122822502e24aea29ec34d01d62a3c129870710be206c42b87fb262a04a431081850a7a320c4ed85ad191514f6075834d151e1c1c42b81850a7a094c38388571042503498a834d151e) (ReplayFast.packedGroup 6 0x4f415e40a98152028c1a6912b28c2094412c816d03f208b40a9811917ca0ed43e481dd0b7d08b638686cf28c2320c0c241f9869a51848958259015205b42a3815302324cec1dc91430dc21c2421b86410e2105b61a694612256096412d80a302da07e40a985a30d3204645f280d708aa0b0c11641f9a8c2320c895825102da09646d68185965e391a0b6c54f069a518429280a92256320c1288e470dc205b42da847324de1854219416da8c214940a3834d2676028c370816d08e61c440c285ad092a4ba20c2c6e101aa473c1fd416da8c2320c89582511c8e0d3437084330c2a1bf2054cc8311c607e4054834d1c5d02a605181f9043202a41a6946107f605a4062816d07b2065c0c243d98c5a1542054c1f901460d34895946107f6094412c81471c8e031406a80d91b5a02a42d684f7165e149424484a883f30f6431684c70a9644ac12c834d06d6054c08e811915f6016405182191f5e16545f280c3009e07e21ecc0a32256096c12c84c70f020d341b5854b02a604640178be50186035c49e804f07b106163098184898f131c32992a2898f44ac1288259098e178c6d680a30dc20d3436c802f1b5a14f42478e95157e167426c815c8a37146c4e789aa8a7b00bc2d680d501ae14f4379869f02b916c606a80c3068116b60cf8be482d34d440b483b48917122c94a444f8b2a113a283c6691c0114067c4856e889f16b4854443998ce4f6465f43c98ffe32ba1b7c04f222a01341b743a389c216c2078c0f11dd50e86227853b0a8a29920c7c2dd15e5028e05183c907420e8c0c7854b08720a4c8e8418f999a063a21cc3a322550e861e480a3074215449ef854f031f063c53f442b8dc21c5a1e4c6e101460e841b6c6790e2d0d9621586e102ba0d34679434f869e2c82147ce49210e119c840417b9d6605ec76040a38742028a135d44104d60bb484442818dae1414723836c81471404051816d067203ec20b40a38a0251dc05141f191020e22051c0a30a0217cc641828081e311c42338ee4815f03c43a240a3a256028c05781f10a02096c3178c830502140412882591906131c01785070526028c3708551261a243c20b8a772486082c1b28abf061e08bc21c8643077102be56080a3a256140405186e1015e0f24641825904a22ecc28384c7051e18b4312924b0bbe14a42de8365085a1c8c37e45df8a0217cc14744838c9a3892147c0af07922ecc2808c830a0e028c29386250a8e0a3c1f186fc851f14040518a7706ca02bc1478c830a0e149c370825104b216ec263843308e50f2605783dd176502be6418501015e17cc14040af8a0202bc2938c830a0d02be28080a304b6151c53b852106ca051c0a786e10c5e09446418293121e131c2ef8411045e10e4241826c814744ac2809477015e028c12d862e815f189c0ad83c9015d028e0518500898f179c31c415b8cea131a057c3fd015e056a0bed03702fa3d9a3cec89304591e06226802f164d140658c85008ed3412c822845f209d1d1684e8ff91cad193681884672069000e001864c8d7b1934327808d17691a7670e902108ce407234cc05b08991a3610988cc8cc738b48258467209d17d6837906d08c638fa2d1c02f003a054a20dc0c501aa085a1edc6e119060d344d343d988aa08021a7cae30bea2c4a117c615086608bc1ec420381ce080a10fc4e1043d02be28080a3074202ba0b6c04f222a053c1b740af815e0a6414f88cb06dd02be057841b069e2cf488284c90b46184430a802b0a0a1f541ed85bb02da32ac4f185990cd632ba2e1c66b09450d3e986834f1cae4274231849f21290d3e2f985bb082e0a4c9ff83690dae1b541a78c8317fe125421c441ba61a106c2e18e57214a18bc23385a32139106e55c85f308e644a425480870a0e14b40a791ad083602a22f9c52528c111ce3b4847328a1063e2928445031d02be05784c7992215044f142818a0e149c2948445028e0a041ff40f181e239542328e5081e311a47f640af815e0e842a880f10bf6168c84e84c71cae012c14c828d053e3b5c807903720e21746111839d17cd168e89486110c2a428c855863320ba022c37085df0a0e2b5a263c46708c6429484a8403893e4a8a051c0a30a62168a051c0a30a8e168a051c3a30146131c38686f30532395c20185f308ce174c84e40a3906e028a2d6c5d1191d028e3848ab92082189c1d186e11906141c1a6912b28c2450c05186d904a20a4c2d6830e8bbf1b542ef85e10c73391c1b54609a4de4e8c756422d845a4252303c1310beb110459b940e8be7100c2ecd0a5093e48a22e8cb7b195911ce84f845f1c9d087e42486ac80b30da41b58059043d03c62fc80f0880742546eb8299167a08b672b84632139056e201822d194e14c42d1815a845b100c11684728b8717d42f98e2306d111ce5468ab9078e2c82116c22d15164cb458f422d88e60e8c11684c722261c3437981410526105c4d29135247d08b611683a308e63a0a2d6cb330b5908b655c90410e120e8c28084730dc2320c1a6912b28c2450c0518521028e053c0cf86d9045a0b6459982930b5b4ba434e84168a032ae47184473874611cc263870d0da21bcc1b585010b470e8c38686d106d61b3c2638527028e320c128844517fd140602c8153005e116484e9041053211342d64473994a151c6238a0b0c4e050482083a30a8e)) (q (ReplayFast.packedGroup 6 0x36631080a8801b028c03c83a501b209f49cd827d0152096c98a81290146175c1a68273001a18845f1870310ae1fec14a82d914060bcc13c8f9319a2460463e42f387822a4a16cc0a30152003412d93150bae0d34139827d0c422f8c38188570ff60a5442a90f301b20efc02d8abb1b9a0f043338a1b10d6050c38e429580b6314c4df854505b204a421d81470a3a2fea13ec0a9001a096c98a80a30bae0d3413980d90c4201e41d28295272209f41df80a300f20e940548621001a036412d93150bae0d34139829504fa04a421d8b1b157a374443687fb022a063c28e8ae284fb028c03c83a501521884006825b01b24c542eb834d04e60a5456882f3088e09f2179c3c714a90a5614a805b18a60b640a18a56852b016c1a68c53052a43dc1e583b502320b662238032852b016c333866d10d61c740a18e88851f094c1a680a30b020c848db4281991a1aa213ec34d190601e405183670292050c2f88bb504e509e61a681991d1e2e5a06cc34d0146094c15a80d9025909ce26e82bb04e6160213ac857159225ec7444235a6a22f940f3c1e7076908be2f08d2881e3320c2f885dd01e1061652a83c715a102a603c83a5015218ba0b4c6fd085903661908580815301e4150942302d203640548079074a028c14e8297262a0d8c0a6869906ca153c161925100be08d4011822f13ed05a603c80a902d2094c13c416981521f440b480a300be01e41d282c3030908be00f8b4919ea30ac18b8b12830b007c847416982d21ebc03c416984ea02a403c836306ce028c1d287d101b20a7414584db028605242ee86e1190605a411a84dd0be208bc2a782c304fa06140ae866705020a3a0c2ca05165234140c28c3c851f1014251939a84fb136c13e8cf302b909f62ef81290bba13e4367861f0cce09f48c38281879614f213ec70710ba1cfc42b87fb0d4e31f413e843884eb02a403c836306ce1f441d2828b04e909f6220851884eb050c0a485dd0dc21374117854f0401061618b8b4881e309d426e40a980f20a5c98a80a300f20a5c14580f1074a153c29083630dc233cc0a7814719060b640c290f9015108b61e08a4083f31c442da84950ad902a602f80a8830b01e40a3836309ba057413e40f180f20a5c078931482bf0f04546415b82f63d941668b4881e3028c03c83a501b20a7414b828b06c607e40af814f27fe320c16c85fb0dc20d6c0c28031044234a426e815b0a46372c67986150b422064116866301e21a7414791ad108a126c1358b930b5a1e8c3d585550fda1fdc14090d310624372140c9a309ce1a94742846721b508b61168cab195e19ac6534185850206120afc14f27fe320c16c805f09ba391c222815e83f337fc1b186e105e607e414a84db09e2473c18c90f902d237bc7158b3f00a60e741b783a0873b3d940bd8b49059a2c8450e8ae30c0e2c4a18cc9fd140227dc50283190a990dbe29d83c117f90d3e50e83c115a10c664fb844113a50a56100860d0c2a0a5445e84370cae199402985bd1bde11dc25442f3a39e017a14ac2012252129a06cc079074a18bc0518079074a036414a86e1069a4c54026911501862f9438b81190186067c71592a30aa2398c99a849925d109f66418e471cf9056e03c8c831c424c541a693ff01461b840af827504f9036603c83a501461b8414e8297051643e437085fb02b61c5c98a8dff069a473c38b81f90b4604a47d7855300be37bc715811900a6036417983af0f660d3a179c3b31db240fc83a9013057a0e7411183ef04d503666f7871707960ecc15e80c501aa03642d684f7040212a42b5885282b71b8438b85fb0dc20d6c641834d262a4a8c9ff91cf029e15440ad827d0a46129424f831919e61854078427d8a4e4cd436785ad01ae223443f40f18d3a0a3c331822304d61e8c3cc80f100824902078c0f11b8107e62d1869882bf053c73c4079932607e41a6912b04a2518403c816919063a1c20c80a3085608d4094825b267651943708b1922860fec26b8189032206d406280d905d20dbc317922908b6167c2e085bf1a86127c24a853113b6270c13e85e50606057a13ec3cb04fa16720afcb8d0282270c2ce85e5228227342cc842305e613142fa84fb27b221f43fc8803100a1e0c5e1856302be1d843f6847d0a0e32622cec1410b321c542fa8cf7162a0c5c616451b9fe23fec2318e0c83f310ac03c80a30c4e0d34a32912b28c24cec96f9251046a07e402f83fb018a0b0c2a7804f003e065c4fb43ef81b22d3475841f980f2320c743815d014610ac313807928ca44ac1a6933b25be518411a8c831d0e177c28d82390cce49442a781f9032e0dbc44a83ee83f328044fb89d3132a07e44e0451b907e01e41a6946124a244ac11c92df19063a1ca32862701460a4c14c82830586153c28d87fd0b3a05741e58667002a461c0cb89d512a227e22efc1990a12123c2b9459d81b2252a28dc169076a06c40cb851a8a8f2b6c9ec8af88a7b18fc1d9442b885601e2211c42318de31b2006c25b00190d061828340898f0a64100447397a2326a211cc7d18e631e2116c22d08ca11c473a422d9d0211a486b41f9862e108a0b6cc7b0cd631fa09ec3c1152902a657983c714e501e6054836f0186028c03c813d069a51847158be4827b02a41b780a30ffa012c06180c5069a44aca308be507664cec1288147033e) (q (ReplayFast.packedGroup 6 0xf42014c029048d0d362f1848a8697398470943338cbe339a190c4071be50c7e26c8e0a86330d645dd431799b204960928c3685e702241d84147828e0f0c51b4147828e287a16cc1fb13710b1e2318d9285370ccc06d4295856a2de42d2428f87c60abc5538baf1b761a140758d0a84fb196409682fb114e021c050825f04da25fc36a8bb5032a4c2a138cd0b0cce2042134c6df25f1097e15a8cbd076e259c2698e0e84b3196415a8963145e0a2400141fba3da215c0fd940302c1052637f814884a70224046857084a344dc34b4205801a24ca0f8c35307ba4d1410281f084930d548fd8388846f0f0c55d423585760512117c21102870f8c6f99414804b050c012421f87860d5a10cca9f078e28a20fdc53902c107de1f1826883eb082c346418d87c6105489a8baf1b7505360a68a2a82c337f4777414f8a722d7a0a6c3c7078a2a820a4ce350a65051e1e28aac82870ef41e8413d989e4a3a093c539049503c604d8e4481d71334265872c81b3121c06d40b98cbe1c8c3928ce681531a4434780da80f3197c13840598ca64f1a00dc3e91211004652c84fb14d1003e20d8414801b00441a6838f0022189c008800d0dee0d3464186e106fa006c1c8814913620164491800f134e0fcc128822f13e501663708011001a1bdc1a6837d1906006c1c886d9028605340b0850d1c86253c03c8059046501e61a680110dc203c409e912a80b31b841a680110dee390c01889b11906200403c813d00b101e61a680110dee200464189b1225603c402ccdef036a15fc254401b80221894006837d00b2004437b80a9017208dc03c80eb069a094c00d85a301b223bc0298e2b11fa431c6df40798022188437b80a900f103ae1fa8a5e81b3199493682e7095e121445640b99d4e0042054c34d1906004409381471d4501e600886f7070d01661a6837d00b2006c00886e1001a1bdc2d1911f0db21774a1180a880b303ac370801119060d34006837d029e051c7338251045e01e2008c27d074a0d348959461002201640a1825e80b302e413e8011074a016489540b9802209f41d2828f28c1004613e83a528c244ac12c8251069a0c7c641904101461b840068e170c5a444c3788da90c120a4c14c85311632450c71492d502320ffc6f38e4300221c5c124850907b615b42e38879069a5184124856d0aea44ac11c80b9181603642f688271036460c60140d9843207ec6138c250cd2146a05cc34d28c209242b68575225608e405c85ed104e208440d884101b20f0453840d98432425c0c683a301b106360fb866903e9036606c83bf09b62c1c0c68b048173086464c80b90782087c18b8a14817329ec66b89eb01722c0a008c57f046a0044254428f84fa1bd41a583a5028e1c14141839884ff15fc255427d8dc24a1c13cd2f30c5d09d632e867d2522381c1314273a3461cb212fc6f505061c1202cc6f5069601644ab425b89a61c9a126c1dd0e5508de0758079814601e2075c0eb014609fc02f800d172a08dc07580a304fe017c32c800d0dc219f4198824c8327164c0c94237a63e3154075c0eb13da03ac05186e100be19543884161885a0582116c33d018107c60f883b4830b00ac226888a8307060c66541698066123c212415f89de1522075c16902be061456780eb014617520c2c0d101d7057c1a58169014608b40c286fb04f603ac2ee8ba4830b05a4116912b0472057c56780a3030908b60af834b02d208b437d827b1b720e0c1c5422d82be0d2c0b4822d06d2094411c8cc10252028c6418b2504b6097c00f84d7046e215c3fd854684bf177c1d6870110ae1fec2a388210bda4cfc35f87fb0a2e2b7212dc6f91bca0fc41c64237a2e645ec6784235a7c2142a116c15f069605a4116827b00b236e2116c0a302d244ac11c8185830a1b9c744418584ea1c020c1c6d310f5057e051815e82d3028c1cb815f9632017a0a0c5890c8a352c609923481e3320c0a48143176a0d9c1a686e10dee1a2407884330516380a09ec5e30dee1a2421982831c0504564c693d91311003e4e38199001e1b62087cb170afa043a006c993001902a66f780a9061d036623a8f3b08da2bfa054c0d5057a28ba03cc34f077e0612006c0d900f20e94051800d00be02a461c8d0517d634042fc8cfd1b9a173c436883327323f8c14740a9815204547c982730146003402f825b00f20e9406c813d19fe340c63f82c7077e2ca414782a51f224dec0c1413d80f20e9408a80d90152096c14d8c83262a050c6f5834d0dc24d5409e815f02d217c209ec0a300f20e94054825b001a320c139811505364c540a18deb01b24d5402f85f904f204f412d829b19064c540a18deb069a028c02f86eb0e3221c439f886d1066096c1d2828b17be2c842238f91046e17c209ec3cf1e8d045613980a3001a017c03c83a5027a09cc054825b262a0d34051800d00f20e9406c811500b611240a0415f85660a3a0a0c05f1c560ed41dc83cb054a05046a0886d10663e440af414180be0f0454441158152096c08a800d0146017c03c83a504e605041e7822c828302a412d931500f237fc00680a300be0e9406c85f902820d3411a829d054209f412f80531c562f941da81dd0a9e0b0c8008e851f4205e44f1427d80be17e46f78e2b00a609e437584a309b62d2a13cc05f273909ce0518079001a017c05183a51819) (ReplayFast.packedGroup 6 0x26a440a8ba311f623e4a36933f10c6191c099843f059608f4095857b0aee1ab432884e50cde468203dc3490cae01ec1e5826d21ee121c1b2410f891a0c2c5cb8e97190d024600f80110cae454c66593310d961a8c31881a10dfe0cec0a4867f0aa636146bc829705160a846ae8d691a4602440748d3523b602746b6826d057209c48c94023858e366a00fc011003e043c0088023239e1b140a7858d0b1e08ba0a7d3df0ea2508427483ea803f004400f80a70cca0844092c80f1b55007e0b08011003e14c429c812507862b8419f8ae4824b14c40a7833f16c5007e008801f02c200441088657239e4404365818d0e0e215c3fd8807078607dc2ba81ab079604944348ae50c8e2c020fbd3df0ea25084274826d260247a41da819106410636008865722020584108892b0e02215c42e87fb100e1cfc0c6857503560f2c434812516c6191c5c041aba6020a748f4418d8022195c880915302c208443a8942125fe136c2748367136e1a9c18a866723d24d943258779092e06f20b0c01104223ae4277865d27be0cec76191e91b660274206414d835609b20a3c0a912cd043e196810e82730ed41ac9072821f0844a0a40cf8cae02a461d40bb8a7e2f62008c00d0022017c05d8973172a033c2588a4a819f195c15a82fb014a027c1a680871bba23a45178ea50152121c32740bb8022017c05d80cf1c361ba4381885d0e7e25cc54282b5069a043c87b86a907960c5496d82f3076d043e4b986670cda272c52540cf819e0f1400883bd1471033e008882d165502ee008805f0176033c15a829525260fd41f9848704e9033e008805f01760ad471c87cf0d96160205dc01112e502ce54d8127153d004600680590c3a004202cc10f06a9004602c80110166033c09c80bb0cca172c0a686e921fe08e41f18146829b0f1451d40bb857e172c0a686e9068a1c0c87f8b8f10ae2154121823f087e20cc42687c525a213ec27e837f0e6a099c3d887ef08f602ec25f82a90c6d053633283e30b960f1451e853504ca08e40a3c32d1b56105420d818c8273033c059801100b204e4374866507c6172c38190ff10ba08e416c81470cce4b1439441478e0621742b28b6e827319941f185cb16621c1c42e826504720b6459c85650cce19a418d8728819f033c087c3c50786283a067c16100b2033c3618a96819f01643618a208167004402c810f028e02cc7048665057e172c08781390dd20f1445a88b7108e43fc3818b8f1e3e090c11f885710ba10fc27d84fd065a20cc39a826716ee2042059c10f00b22d8c49585ae8023033c1f189bb1ec602cc0088160819f0044067810f1c1100460a683e313763d8c059814d1376033c02c85cb07860b741e287070a222824008885706ba1ba4426414d819e016408783c50d86290a067c059021e3e3c0678b6307c636bc5af870310ba0584332830727ce1592067c0591f1e16ba059c3071e521eec2c7858d0535016602c86652546016406780b31c6504e61e28a42819f01645b680b38cca4fa438886cb0d8e0da202cc05918ea28c202cc10f00b2033c059814714620f0c32b83c502c2284c29a87070ece215c21d87fb100e04e410c84fb10c6157460d8479109e285a059ca9d019e275c0878059019e2db40a386570e0e215c42e87fb100e1cfc1e3814d0bb605844508a21113a4c74374843b027228a427d88630aba11e44278e190b9239ac426823d05960d1c35680b30fde387a09cc3e31ec61e9c53c914f125e473c2c880f90d961b1440080da819f043c09c81f7028e0f8c7b180cf0c7907de1e18139821e2db49f48147019f473c36286cb0cae0f8c89f892510023ca439481e5112e19242bf821304fe129c067841480b3043c02c8139128e043c0fb834e82732db40fb8b63171614d436040598272251c9f2810f00b20d3a09cd3e5021e2db47c7805907a220345b1405989de04e402c820b0816238209cceb909de19f402c88eb0b1a0c4c19580da821f0034160861d03f60b048f6885d0cca1a2c087885710424f8c11c82d902720f145af413983f61b942d7410f8582199495186e523da21540fd85cb05822174332868b10ae20849f1823905b228fc51983450e7208fc4588b8f009220cc96882bf10be206c40387fb04962a045318535087e04e408784fd0e6a1aec13342d98cca4f3c19a87d30e362044157809f0cce342c275924b04da1b2c553827193a20ed2125c6e503f60b048f6885d0cca1a2c12585af14c5092e332833509de09c20fdc00d03f62db41e282d882731b9429a84fb1f9e218c6fb87e104961ce40868139083a1e242e6873485b347b442b81fb05822db4410861d14c2110429c85eb0d7e47bc28c42c1801a0ff416c82c106fa47b442b882127c6172c42e873f10660dbc4f7437d83f628c2160c3c707fa07ec16c800d23da217439f8857106620841608a191436172c9f1836f8cd640f460b8b84858347b442b88210dca0f0c5b68a330b964f8c33582c085b3003416c41fb801a07ea16cc5e928ee0b6218bc48d02ce32f436983168433284410c41fb8cae4a8c9f491cf0d8e1b2c0fd8369856a4b6c4bf935904d90d9e5be8b5f024f110409343658cce192a1b1c6f913cd0cce37c83f90cfa4a441fb83330e4d0a3e3e9828f0e350d5e1e28982869f0f0c1a74355953a0f1c513434f878a287a123c2dd0786))))) (q (q (q (ReplayFast.packedGroup 6 0x12641d5860f0c1618841a5927081ff01440798ec700fe03ec7e180fd205202fc81a84b500ce037406380c51ac2108414c90030082138c166875310ca1f5c0e882eb08fa40b481286310b521a6c1d587210c4233cc2168218817f03e407f8ec71c4a049494780bf207603fc0818fc301f23b1c082902901ba1d243aa82431e42389401b80bd27ee016c271809520060afc16285f703824092123d02f24c240c2121c7490eaa0b3c442412581fe38940818fc30186051205fc0ff024a4fdc1239039020a40a417880ff1c4a018407c8ec7006e040c7e18243225240cc25f885b1f5202fc9474247824a041481482f101fe389407c8ec7006e01fc0818fc301ba13140e593f723fe090e07f8103018e030c93c84ce828b133c0bf8144817f1d243aa8747020a40a407f8e2500c203e4763803700fe040c7e180dd017e07448168095058a08a61d79024817f030c06280bf097e40cc2b4857f226d049607f8e25253240c40928469206d07a60e281c7028f3ea44408f66824b4a6481884c3020a40a417880ff1c4a018407c8ec7006e01fc0818fc301ba030c09288d90e9647fc03b84cf028b4994790412582063f0c0e581c9038a071c81c902d1f523d9c2da935107e2398a075ce070955000e124835b024a03ac333824b0006202c638800d173218a44fd8cef0a7611042f782391cd21f4c5848cfa81d7092c00180eb07c20f7c4af8e071a1503ae12580030cbe08a455382970e36096c54481b3260901be15782e2800700345cc8003048d01b696d82b512ce32f45bc834d0da20edc9ac84d307d6442c17940038496000c157832327f1000e0a28cfd0496000c06b8191076a090c1db86d119c624f415a84e10d361ca4125814503220edc15a813921ce090c67183b50dae2f8467f85f920a242d41bb8f9d03d24bf487185791989000e0a2824b00de01b467d865925b60ad436a800280db01bc03680eb19fe051467e8ce31122331449181990dae1402075c1450d66092a037c1450496257c5df80c7028e0c1c714406d828a33f4125813917c2257c23c8cbd114633ec662806f09b615fc671806d19fe03ac5df406d8dda15e403641458496051462a8cee84b700341e28b98828b0f8c1ef824b12be096c32c82b500061b541dc8145001a091c5cc425b87c633fc09c8be10dda0f2c0068b99049633ec3018d45054a0cb49fc8246849f4ce4438873f1a8a288c14085c282d306740b4424b96360f0c124c00d1731091e1e28a88848747a41db82ff153109061de800d16d908f63ac83c3110908d620e83512116024a117c4cb1c9908ae29288088433147c22642098dce28b473642079b66021c20641fb8f0a4a220a7c14f1b8506f61d781bc83ef017c76a898083e339c444641cf9c6e32720e0c22b001a09820dfc3e301660a520b3d30b0daa059a0d5c181251d069e22d8459018e1e420c6c6f50e19058637c83e70492502a09cc39b027231540b041338d9e04ca0c3d031098240e209cc13907ba0e6c59d8edf0c5d061688a806b1cbd05ee2cb872682c31b74388865503e105762a881512645056e7038b44829f1144732414b813e041a0a4c241156d05162f18195176a093c05082fa82730d4c1ee81ce82671b4c36b8634825744a43c584ac824b2ef461841158cba381c08a858b1d85045632e8e0701b61e84060410f86a60fc496d4029805200ca06cc4e1034d032e35a84aa802f005c0c240b190f6161c06d4025802202c40538025003e017c19889608163007c02f86572546007c00686ff00be0ea4123865712261c42012c01f00be195c951800d0162007c01240b18162032c006801f0dfe0ea446d40b1803e017c32b92a30022032c053800d0162007c02f93e901b2203c17d40d9841216ec03784871b6e385415893f88197007c02f86572546007c00680ca81630034008801f0162029c06c805e816302c42a2853f131e3db2058c10f003e017c32b80110e0e217442f873f10362b1c2b08f6109c216cc35381ed0cce02c40ae8235028a00b435e410f803e052406540d992c20a4c17d40cb8e0e215ca018fc68177195c8808c22803f003400f40b1829633aa00fc01f0dbe350c008407b84de096a00fc01100f6007c048c6650e864b1487c86cb07c626c44008f291c761ca200fc01101760d24106820700f6007c962809101524b0200fc011003e02c205dc0cb00f717a4008801f00f603640878665014e0cb46d593f9047202ec42b882127c62db417c812917d20ae41a181be817747b438387030dd202ea087c349041a081c33280a7065a36ac9fc82b101b6121c4a7806f11ca05746f440d9802201ec0538665024902ce12f896080f701ec048c01f0466004203dc6ff003e024432b80110bd201ec8a98349040e083406c82890c5d01ee32b9153003e00440a4807b07c2064409c407b8022007c08786ff07fa0684383885710aa1fec3e2807b013a455419c81c1101e06549a8812910122c8c2a9812b022a061c0598f6502f62d24374834521d643b4177837a82570f0c28a815b0882266a03dc01f0e0e215c3fd80110692043c06c828900f604ac6638b01155a2b947ec8996825700441a4801f01b20a2403d8667021e0e7c7be8ae881b3195c9b2864b0572036203dc01f01220f0c4958011021e01ec1e1870710ba1cfc42b88070ff620846638b811736) (ReplayFast.packedGroup 6 0x11b4712854f0c4e069a026d02f206a11ac81b4043809a013c05f811d0a4e010c07d404d81fe40c405f902f009e40dc021846b08de40d4712804d001a05642938505220903fe05f902f009e030e2309036817f013c81b80ff206202fc06180ff2062013c081c465206d03fe02d8009020603fc94c9034820b11c47124103a22a389207fc04f01df11c481b404f81de040c027902f00b6149489786610255013e0828009009e214471281031d8e00dc06f85a1000a03fc81a85bb0b6a3f0c81c81cb024240cc25e841d028a3ea40b5820302e6054c3f7417387fa40cc0218d6108f6155418781e3205a100481486b50b6105ae002879502a71d2c9474145834a08d2092c46d1c49048689480ee820b358487c41038012010c6b090f9197503be0048851090603bc817804309423b1c292805b009e16d481c85bb1f860014715815309263ea45bf9033034a15644bb40ef801221449fa8e24808703bc817804301fe40d2021c0431d8e03ce6b0924e81df010c76384a101de025424140ef801204140218ec7036e3f0c0da8fa9038a013c2d08005034240d407781ff0f2e11c481b85251086040a021c04f008640bc0798121024a010c08d902e824b17049308482824303cc0d081b11f5204844938f66824307ec71280df0ea64dc2079c04301e5045e81d82f12051030e3b290348087010c06f80e11c4a46fc7e14043809e00240619037022e3d9c4288043034216840028e2508da40d42dd8120822f030c81b8043009e06842d080050012045c8fd903910a2389423690350b763f0c0e59274818710ec6b08531024a3d9c2378e2501863a840998526824b010c0d0804f0b42001409281b1024104967d4804303422aac04941219f8649cc20441118d461adc358902920760bc48e540c3822e0134061404f8222013c16490368237127c0284111809e152a081c74d01ce00149019002809f040c81b804f206a00242358471205e389429181848207013c81a8525205e03fe004846d10a23892038c0050b2a13fc81c404f809e01c481884031ac2149c36786d71bd902fe2348e2480e3013c201903708c240ba027c525112a00246b093f70992498a002c04f1f8601c471280bf009e3f0c0048005206a16ec07f82171ac24a1c49e40ff809e3f0c00290351ac203fa038c005206a013c7e180091ac201c407ec0fd01ff16ec38b40fd8b76085c1ec893c80e340dc0029035009e3f0c0048895222a3c8400c817700e1037688a801902d501466b08710800b00140258e2500a2001406bcd61240d001606e902f000a035c91780ff01ba03ce8178095801201aa002c0f31ece013c7e1810301ba40bc04a80f31ece3b1c0278fc3001235840358e2502ea3c8402d80fd023608542a18b3f034216dc7d490390222001481984291ba5046e6b08009009e3f0c06e902f012a03cc7b3806b1c4a05d479080fd0a4a046c98080fa823702540278fc301e63d9c6b0800901ba40bc0358e2502ea3c8407e902d03a6018c76380e5042e06840d887111f52044408d9039096e001417a9033204a190c16a82328237039403f800924c240c425a82f5204a1a5c81d82fd239a4dc207ec3030816003459f822b0e2200b408d830d01fa0ee2082c06b1c49040e81b817d02ee38948df8f2081fb0b547a240f381fa03cc07fc4db090503f60278fc303b605bc44089270272448a079c04f1f86249c7908ec711023ea40d481db02d6042406e902f24c244a481c8005206502fe81b817d0302249c790409581ba40bc26d804f1f8600246b0806b1c4a120c1518471084e210c81b851f0a4a3c840ba8f67012a02fa06ecec701ca002422f846d2062389414c9115053e400c00e9029059a138c118875b20761cec178831c817f44b422c407191063d9a027c00900e238940278f6702e602fa027c881009d02fe4288f20809f01c47128009017e2c7479080091f52068c027804b20063b1c14f90291712437c81640bf80e23894004885080e302fc03881ed099e03740f380f281f700340aa40f380e207b40a240dd80e207b444084ce818700340ab40bf80e207b40bf8f21099e0d4c92840958242220a028c46d205d002605f9035018e002481b846b08ca40bc91790308013002405e8009018e40ec028922f205d01460289039017e40d425c80dd08da389407e80f301f640a47638fc30d4a03fc2d38b0c80a302fc81a84b90012037406380c324c244a4817903308aa11b4042802f003a389488b80fd01e605ac7e190291d8e3d9c07f82f100c6071c8e64009817e40d406e8483206203f407980fb00ce12d422f90291d8e3f0c817807f01fe1d54004903b05e207a43b0400981fa40a403380bf206a12d407d8fc301e63b1c03f80ff0ea60744816875d0fee1f5c06e8051207200248198421106211f42aa86310a1e1f942d086a32231002607e902901f63f0c0798ec700fe07448168d610852040c81280090129014607e902901e63b1c05f903501f63f0c07f875d0fee12d406e85a70396139c3518050820719241d5843519e650da004c0410f5a01fc05f9035018e0bac155885b001218c47d490390ad2124207fc4e3012b0a648014051817e40d425a806701fe40cc02880f31d8e01fc07d8fc301fa40a406e82992006010416681030ea60252081c0bf01ba35840e8875f205a0bac81286490b06)) (q (ReplayFast.packedGroup 6 0x444888403980563f0c01c81db007e01ac44180ff024605bc02285bb090501160158fc30012011410e406ba06e00ac7e1803903b6010c6b0816f02660634754404582c21404038403f80563f0c06e80398072010c7908f67021601448199031084212ec033802b1f86021403587750fda1d54418847d0aaa18c402290390ab23ea403981a103663b1c01f809301c6025c3999029057e08841538f45204901ce0158fc303b237540cf4045a0620144819842109763d9c04a845300d61dd43f6847d0b9e18c441885550ef61ea43aa85fb00563f0c00481df008a1a5c8128073015a02d481680b71f522e7c0cf40b787fa199c02890330ab649743778373244102d626c87250d4101ce0d080b500e63ea205ac1a100563f0c0218f21011206cc45f8ec7205200fc071809280e700140c54045a0620144819842109763d9c04a845300d61dd43f6847d0b9e18c4418877b0f521db401c80431e42042c0338085000a40ec9f986730c0219a43388299200601143998221044e01cc7d481cd0ab602d405681a1253d02d642687c700563f0c00480b50796371c18483dd06f6132c15e83e31a162fb205ac3fd07ae40b2056c02b1f86077c00480b480e7019c0289033010a010c790810b08420114399802b1f86077c00483af205a074c03980ad016b086c43a85b7020640d2056c0431e4201143b6875500563f0c00281a1036604ec763823b012d01ce1fe83d680d7014481990311ece108425d803900863c840858067010a0014039816317b640e47d4902d0532400c022806b08fa1fbc39a8225045101ae00480891b660144035409580863c8408580512066108425d800500121f7c3f187ed226211f4039816317b640e47d4902d011236cc035c3af27e500e60218f211c4a00e47b3810b00a240cc81884210976019c0158fc3010a00142418469206e02ac81d806b2072075403987370eea1df411087ed0fce11f4229863127e619cc8d880e901be40a476382d31e8901ae0158fc31ac210f2015c02b012a3b1c03580d7205d01ae01580951d8e40d4236806a8057010c79080bf01e63b1c26f87570eaa1ddc01580b720623d9c26481e124f100ae0158051206602b425e81cb010a019c05a8760817f014481980e5205e107405680431e423ea42ac87c10f1e1fc41a840b581c2039c763806b80963892015c0e500d63d9c05a93f705d20024264910508b600ac94b902d0c220bf481d40b580d63d9c08f800905de0bac178902d204a40ec045925880d702d4174805120660394817841d00863c8402380ad097a072c0428005021602dc39b87750fda03b471280bf1d8e041481480ef00d50416110805120660a448018225204a0b4c15e863108f901ae028903300120bbc17582f1205a409481d806b099a168427b40eda2621d3407640ef8d6e1ac408b40e581ca3d9c05f814481cb014481980ad097a072c04280431e4200143b28e250072039c0728fa903c247fc044800905d2036c266903b05fa0bdc114902c81cb38940218f2100a240cc41180ad80a240cc05684bb206212fc05e903a815b02b476380431e4206b407280ef205d02b6072902f015a40e408e84a120690396056903701ca11bc712843b08c240c481680ad206e40e40f68043053e14bc814840f24de1004313855681cb02b481b8105205e03942378e2481cb010c79080ad206e041481785132072001400480e52076107c6d98ec7011205940868fa881cb010c7908105205e011c81c81eb001203942658dc5204a07b417b81471b6202240438fa903722834763887710b5051e0289033204a18cc81790290532400c15587b50fe2001a0a2c4a11d8d04160218f2101ca128476381ad01dd03960569037206a041404a80e4823b40dc2358465048d02b681c80ad023a025407284828243212c0e887b6823b40e40048d61099616d4931409580863c840d680948187396c2ca40ad89aa11540048043015a161402640ad89aa16d427b845524de1e3403ac6230a9101460288ec7015a3f0c0218f21035a025403a80c2815b02b47638497206a04748178125015a03960258ec6815b030c0218f21001235840568fa9035203f404a40ad80fe030c0218f21000a03fc7b3810b015a40e40ea80e515220ba489481872362037c0718e25023f0a7c81440e5823a40bc81a845f01c904760218f2109363b1c8948493012a06b47e1925b090503fe08f88828187030c7638051893a0142061d129018640bc24980fe8187030c81840dd8012076c06e40ff80863c840d7809481df046c04a40e5a25240c204ad03501ca010c790803f000a02549348e24812b025481a80431e4200fc002902f08da1d0471287570ede03bc14c813b06be400a077c0431e42042c0868146817f010c790810b035a00fc00280b70eea44c43b6823d027501d624b80bf1d8e1d5c3ac875500fe03843b787770f2e03bc7d4842f00e903be07080431e4206b4077800505b61cf203ac07503ca15a41564075a062019c0218f21000a002481c818703961d8403a82e91ece07846f840ef800a16842da81ff039640e2076c04300ee3c8205fc0431e42125c26f8ec680d700240458db32072010c79080050c3213347e1877901da072c7d481a30ab207fc3c987c0809b0024026806b009a013c2e986270a9d013e81a80ef1c490136026902f206a) (q (ReplayFast.packedGroup 6 0x279204bc0950e1a1b44094836b22262dca04ac0950cf2025c09b813512e9025e04a86790e1a1b44094836b144e04c44ce40958e1a1b44094836b012e2d9c316862b16de02545b44097826a18b431589d913b6278404ac44101b1024e068861d043e00342a2899c81171be46f283f11d9229140f282510e5101ee4ae84aa80ef163c12688ea80eb233406d872906061ae2019c0331a8101ce209841680e3088c135405380a60ca2035c58f01710116108831e80871fec403804280671724336886d10de21c4410881d11e5005678c841503be1a4a009c9f50a76319a004c58900122d444dd80330026003400a89bb1821005600980091d3a24e400a85030a9d005600488d10d2a16241bc93e115de078c2bf40138c4e00260a0801311722d742c48eb909d2002436786c503f10026004869b16c1004e9f08589002a011410781b115de15c4367800900f6004a022c015001a16245bf87870b120114366801500e200345bf81550456235c03589450c5d011600a800d0b122dfc4dd89a100122d8470881550456235c022869a80e32f3407d40158b12291400a80710db6456c3024071802a01c40398075002901c600687bf0b1201c45b0407583ba00344dd87bf00be4f842c48db50752235c0978d3922b501ce00680150f7e162439580718d9e396200ac0150b12242c13c401580e2005406280c7041e03d40398b61258a19944dd817080e726ec006869b12c225ca00ac1dd13764f842c48073002a134c3f4821480e707741f9807680e326ec9f08589020201cc03881dd11120c0c03a807796c21b3c05840758b12134c87d856c80e304042c4872b0e5a1b3c182856d09a601c2039c34104e501c69f0858913a2005491a8aee80df02a46aa406b8a0615bc98d8683102d011649785032636011457d40398272007a019ca4500bd00a690992150d71008631480198042006432e848d0306115c180864f02d2066c34082851c0e330a00cc65d0032008403580290c4a00cca3b871106763a5c00b86cb124a0ecc1ef811480670084014803900be00ca01cc62d0c4a1974035930d06a601bc01c87a707e20fdc37c8385190a0eeca1a8e070702067446684ab0132057201cc6250cba0064035803909de13ac27986b70d6203241f683bb033609dc70340398cba12ac01c80c080df0d4c32e801900d61b2443d8e950ada0ecc48280b51c0e08b435c406b833232e201cc0f70fd500ce00c862d13e100a6010865d261a034c2b48cb880430084246865d00523594242808b00321c443658def076a1f2415b8e0700661c9413140338cba0084246801900521c446b284850d9637bc15b808b0f92381c32e88a504c500a62b487110dc2034a010c65d0e22022c32e86c90d961b1474a856d004200a425540218d9215b474a86c50d96022c010802989de381c40090ca80431b2446086df0dc215cc0ce8cdb003247241d7808b0cba1a8c2aa80c1094e031407b80f501321ae401080290c620aec0198419007201ac03780771a7e119c69e406f9a42345468c8d1f1a3a02142598067024101ae3a3874f0fae1cec23f8d751096362201ccd0d1aa6119c6a840298dbe333c15e40198cba00a400c8e970cb6508c168833100720b9c170809f055e1a5c70386b88073006432e87110d92230432d942305a20c5c74b8029266600e415782d701d500e619886cb05a2197417183b3013e36cc35c84eb07da09b402f8c10803300a432e8569090a006438886cb06621f241da83b91b8a027c2798070803300a424484850ad2023432e802d00320d6447e87c90772371419282af013e0b9c0ad865b007100a6129806b1492094c2b686c90a1201bc052802880df3a5c32e84ab019601bc70340718cba0b8c1738b4505662a92035c317001a034a031c65f033238e46f289c70d960cc438587dd12463a9443c80f10d710146335824e809f084c105801b07ca036a026c1bd05c5011e15783df076d01160298119036a0542021c4fb05bd00fe018801d04c100e6a3b8de88057010c01c8ad9007e2fcc316832d074e189c3158c5b174200aa021cc630086011c62d801f0089011e01c8c5515b1010e0218045807e2fca021cc6300722b6460a89ff18be0ff41b8891b123a31840218c6523da40f4335885d073e43dc39f83d4808700e456c891f072a17fc1f38e4b0df22d5c1e28a5b06a620046f081f1177d00fe006825680570ff462e8c6512362474630866d00722b640158c6321ee377c8f68f070412075c42e82ed104900e60068ba68057317433683fd0dd62eb41d3832d07962adc11c824f025a317a009cdb7001316245b083110e5500160229035007200fc22a843108b6004c81780051c4a00ac7e18043001211bc81b85bb09ee14b403a4045802640bc0028124807f004c81780051c4a00e4264846d2069004e08d8039084e00146b085d3009a115402786150c1a112c28f80cd1bba1b62002c00500563f0c028925b009612a2002c02b1f8600246b080fd00724a6401c84c900563f0c0028f6703b649e2002d037205e358414c9003000a493c763400580863c84085806300a240cc20e804700563f0c042800500261ccc39d8775007d00160289033083a010c7908513008e01ac221810b00563f0c002823f027e1dac022877080d7010c790802b1f861f6c3ec80458e761dcc01fc7cb2072) (ReplayFast.packedGroup 6 0x159c9798009001a005402292fd001e44d46dd869b1b921c6a022c01f172242dc0f68575008a01ea00ad2f3001a0f8c7b1845d003e00245c890b7065a10540f68a25002a01f62ba807b92762e0a039c27b11022ee2000c001024101b600081d080bb0004463405b80021cca029c0010ec501465d79414804f009c57b404d8df20fc40878a45072650d42c6867680670f8c0198b9500d9012e378800d138e053a005c72d0016170201cc0d507c2064454c403387c606fc15a85a512ce026c1db81e50151008627a865f013e01ea000c021077e232401c804b021e0004019885723da24fa01cc04d0042003401c404d8066215c5aa800080730ef446f4033801a00e40198269009500ce0268033100e012c040808500fe020c95b8051001a01741e282b51152029c9fc829d1d950146025807d062d00ce0198021077e014c0428081100e4adc467804b078a02ec44d403391860f0c019404d80420ef4019404b80960004026805125a101361208020809700841fe804b12aa013462a88d4809700040258051906a216402a404b809624d431089308097021404185cf0c7500e602880218002008438180010dd223fc00086e7126a2cec4864021921a016c03980390042215c403800101020214a3b89ff003e012c4a04039800200e44ac4073801a18a447a8c550d5d0176040808500b9016e42b890d0002016c00f8073011e025462a82bf0f3625541f182b50efd025642b8073011e000400f885521e601f404a890312aa256c37482b50132025c1e580a70165025e38c8d41012d0266457800d078a23c204bc667176e24d204acc5500e5023e000801f1066021404193091f220cdc49a86670c3631544ad40738002007c42b8833010a020c03993091f220cdc49a866725e6186c4ad407380e623540068e8c80e7000400f807319ba234a039c3c3001a000400f92f311e1017647392b711d9016e09c890c80ab024c3834053801a22ea019c00d11cd00060198053000200cc1de891680a30ef41df88ba809b0efc488404ba56e2482023d30b056a0d641db83f500dd000600080a300950006028800111660f1498688f6800301f402380730002259497c86c712fe196415a814c800301cc02383cb00020844042808307c60f841ee83df12da241c3768d4912d638e432f83350d960134276809b0b82081c35c404780a600048f4832d00b900060008899125a011c0008949001a23dc2fe8055254624a202ac1350a6e4bea000c00d0bfa0004951854a808f00cc0234051801a17f2023c05512ca003402d88b300a225b40408085046606645e0804707a6241c376808f12d638e474886cb1a9a1f24268859a811f06644b68081010a01fc04186a30cd635241e580a711460edc3e68eba80ab003447b805b116601f42ef81990786237415a827d26161ef402a8ddc80e7003447b805d8786237202dc3c500a7003447b4051806600341f1856700a222cc0cc88c1138e4bf40c983b70e521a5c0228649123101461e288f6809717f491440338db600342fe8710805f003401c81ba805b1a9c39785aa804f00346fc400f87be003a00ec65d23cd004e6088011168d00061d3862d001a00048898b730026007402886db00660f2c9648d4300b10076000862b16d1004e000800d16dd0006013870d0d9e149c00e862d0c56009c1ad8051012a444c00082c9022619e40aa8f2f0026110404b400186b60254729801d0c5a009c1ad80950e1a1b3c3139113089e00040168f348003398c937910f098e080414f828d00962144796876900023c7417687b8805b4bf40aa40278c5a009c00e862b1931009e00e9175004e18b49968236804f025421d83c300a2007488983c528da207c41490f30f860d8411c8027005a18b4656402d87960074028870d0dc61c64338862d15e229c413e8ca4804f0074208862d065a2bc200ec051003a10ec013866d005a1b6c31583c506da29aa016d46d103e2084879884112d1009e88980271926444c00e84e113ca15042ec4027812a009c0168f35112a46fc2e2402d804e19e4313801d0ba60d6c04a870d0d9e444c8ba8f3500b649440a8811913ca065c7d980af0b72124c2b790a92146156464440278cf200741ad870d0d9e444c013805d022619ec0a88307005a2d0a013c70d0d9e0d6c00e86790c4e174c88991750226029433d8b8702a20c1c029802700e619e41ad8151004e46fc01790e7050e0d5c0478af4805f082c151832709d202ba00ec09906b6025438686cf0c4e1e7422c8b3d005e0074a1e8dce81331c343678095053e02c405a80ad013102d604a80bd082e46fc7978f3508c23cc2058c8cb0a5502b6028866d053e025488983c5082e29d48df867905923cd204cc8cb1e6d014631586272226328c313862d1942325488986270e1a1b4436686e3013202b431683c3016a1c3437186cd0c4e0ff405892c90796014427084a30cce258c64f40b587fa253466a8b0519c24b241e583c514fa014438983df04b2337a058c0ad0132189c5608e6e815b026438686270cf20f141e18307142d02968ba8ea08133189c0068b6a812b025438681290d9e189c04c85291889026638686d102520dac313809516d604d44ee40958c5a025438686d102520dac36791130a522d4c626862b012f3124621803307964b240a48ad4812b025c09a80952226)))) (q (q (ReplayFast.packedGroup 6 0x1b6c619862f0bf6000c68a8d231a1e007c68d84611a3a132430886171a4e34445f8801b0ba21e8c68387ed010e03e424b8d1f000e344c1848dc7045e16fa00fcd0f1a46002c68a86db0dbe1c3c25082e7005a341a001c6dd0db60014619862f0bf600ac264801f0dba1b6c0028c330c5e17ec01584c9245e003c61986dd0db6001431785fb0056184430b803308de1b1c36f870f004e358c0128bf1092e469c325874700422e74001853b189500ce2648061001635e46d38d6901d20bc403885d10f461e9469a87ed01f2125c5e78da11b26001c25f8d6d00a6070c6e2402b801600ac0198036807716d42a940398516345a01ac00b1ae6361c6a88b891a61003e619800f003217ec002800b005600d469180379af2366c2318d93094234d46c285d1051635a201ac005001600cc68a8d191a3a0bbc03384611a36124c2508d1f1a0e12ec02080e3059a21940e481d71a1a4444692403380161b6c36f870f08de11a46c78d7309420b9c698802d859a063a015cd0f1ab211a46ae400f800a13240078d0f003f3574237922f1aad003e00c86170c22003c00f4027801634542378d70801f00642fd800b0dba1b7c0078d151af6357c23794411ae2469c25084270d321d1c69581ab1a6d003e00c870f001e04aa012cd630ba234ba007c005092e2f3c00780251ac611bc68840258e1e1b1c32586c50e5217ec36f86e100ca088c5f387a3234e1d1c0108d1b1a3e107402d8109006a419468440218db61b7c2378b9d1b2a151429d816d18ed007e00580190d8a184439486170bf6348c6bc8d8d1b4e35a403080e905de51042e887a30f4a34d43f68497179e36846c9841d097e11ec02e80530aaa36940e192148037002c27b88ef01f2006c6bc8d690ba234d200dc6df13922f4a00cc6dd0db618ba007c00f1a3601246874005852e0a0c00f8d7d1a2e01840058d6f01d21b7436f86e1000a0bb4421801b1bd235fc249801908d200fc6c080371b0a0afc25d80ab027a21946a781ef03e6219a00fcd170db61b7c237891280371b7436386c50db627a200ccd7d094234b200ac6db1229004e2a78d9a8023153c691400f807a00ec6ab400b8db61b7c161854f053a3612004cd8308ce35fa001c003001e0024008805510ae2084005800d281e227a008c00300160812004c003001600345a3800b0c52000c0068a85001e0024001800b001a227c0fb8a4a801f1bfc0058003001e002c001800d06ea25ca004c6210006002c0068b470006002c006893300aa215c00489c92805003e0068013021e25ca001c003004a006400a82b50cb200441728961065e09540078167011a011a007c2b50cb20044172825512c20cbc044800e8023021c04d80a1008e003e0ca819100dd000e0018363001d000e007810f001600347e3800f07e2043c6ce800900aa217c40d885d0e7e000c0068011004e3c4429a80208023003c0878de50312195c1a989b1190a0024005805510ae003400d84fb0aea2b1c71380111cf5006e403855f09f63f1a007c01b18aa003a00dc00d0016002400d8d9d07e2015442f881b10ba1cfc42b87fb003e2724016802b12861fec4109083281e3322015c02b024e32d2016c00328060084015401f801a002c004800f003636741f8805510be206c42e873f10ae1bfc00184730066007c010c4e10059007e6148b6e8037003c004800b00c6022a007c00b048a002600d800f001200545ca8c55263d006e004800f0099002600480250012006600a8cdd00164302008c09d015100266f28a450aea002402a8857100e0624008818900aa215c403800900160efc12e855f1801004657388390abd003e0078003002200641fb83f90006339432d800d00f20b444308db701b601ac3438ce90632055a008cce5002a4a4400840198cb6003c005800d01260d8c745400f8016003400789728023195c33e84ef003a01dc19e8074801f003c0878011001e002400183f106a637943dd872900e62d92008c00d0cb60b4400783f70006339419983f90012008406d400f80223154006800b168d000e007800325e64432001c019000613bc32e93e51d861c7c0fa8eb880331b1487c86f1001a1be47e580158016017a001c0030df2002c02f800f8d8a473a001c0030d8a43e402540038de2312c37886ab002a1bdc001800f0df21b8c5e5801925e6326a00cc3450b9237648cc87f906be145a00ac6f1001a2dc2007c6f11f5d002e97980190072002c00c801b046600648e786c50cae454c005800f07c63d8c00f8015041a02a4067817a806732c4021802a803f3ccc395401b81220062005c019007200641f1821127be47a400a858d0015006600d80190dee003c00f829d00a237d200fc4810031006e41d801907ca013c00d88eb0285006e1f2801b0dee13c42bf858f07d5006637f862f00320e6c14b801f001a0a3c4dc40198dfe18bc19d8ba0802b37cc20a400fa5e6003c00c8a78801f003c00a80090466024c01992f307c63d8c22e801f216e00342ba8591064e10540f6807a802b003c1f18f6308ba007c979800d002a4bcc1f18f6308ba007c006800f0d1e00cc19380a91e3226e2019c59303361cc200ac729138e26e2007c3e3065a10540f68f6308ba007c00492f31722003485b800f0e521cb44e3807c801f0f8c7b1800f0cfa00ca007c3e3065a10540288f6308ba) (ReplayFast.packedGroup 4 0x1cec6d9831108fa01a40a58631057a35aa00fcd53001635dc00386dd0dbe10a424d86991bd234cc0838d3f1ab636cc0bf81ad03fa362a00dc6df08ce0f3400cc00700061b246d184cb09de124c06180030d6213cc00384cb0d8a1b2c7528728800f000c36e86c50db61b7c36480070036007c00c8021004610ec24984a109de15b47d78d9b1b4234d426084210d621c9c0e783c9005e015441788570ea620843eb940d08f9008e5eb80228043001c00186251679007e00f8c331b49007e00380030dbe13bc164401b8032003c6914019800e1b7c00186db02bd004636d86df0022003e36d86df0585001e003800300161c3c35c86db0dbe02f4007854f185d003e00380128013363c6c884671a35001e29885bd17a9000e007800700061b7436d86df0012348468880191a36006c687862f0bf617446838bcf1a3a1194008401b80122f7200cc0030012348423580139866348a004c0030012004c5fa80188027000c00480131b3211a400ccc331b45004e36e86df0006001c6b3800f0e1e109c5e78de918d634cc6ad85fb0ba10026233847108da1b6c36f80090a9e364a004c6db0dbe004c3878008801f000c0058d771a2a002c2368d710e1e119c6b98009979e04aa003c0190c2e000c01c828b0011001661f8d5a8007003c002800b0dba)) (q (ReplayFast.packedGroup 3 0x1b7c00386db00760022000c0070db61b7c0008d9b00761b7c36d85490006002c38786b90dbe1b7400b80070b6e354400c8d970852126c34c8de9020e34c469e80051b6606b401a4019800e16dc6a885a11b32000c005870f0d7235cc07486dd0dbe018435184790966446402b87f50fe610643f6806d08f6361c2aa872503d600a2000c6dd0dbe441c387801700c2001c001800b08ce006400d84ef0b6e00746a9801f00ae367c0188419097600046ad802102f247ec6a340018062354c0058d77000e000c35186dd0dc22b7c0a580011b66362a010cd53001635dc6108061000e000c3518b9d00021d1c3a78d8b0fae) (q (ReplayFast.packedGroup 1 0x140038001002211a4238800309de3662003cbd50003004c00080058006001c312926e8003001c36d86df0002008c002846d08c600ec6cc40058046) (ReplayFast.packedGroup 0 0x692f3000601645ba80011a85000e87c8001801e000415080148003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33568 : (runProg 6 (evenMask 217) (s33568,get4 s33568 0) p33568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33568 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,Z7485,(R u1 Z5 1)⟩,⟨Z782,(R Z4901 u76 76),Z782,Z782⟩,⟨Z1614,(R (R Z5617 u43 43) u107 107),Z1614,Z1614⟩,⟨Z2630,Z6785,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3959,Z7714,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5039,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R (R Z5790 u43 43) u107 107),Z1897,Z1897⟩,⟨Z2855,Z6877,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5291,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z5869,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4749 u76 76),Z561,Z561⟩,⟨Z1372,Z5396,Z1372,Z1372⟩,⟨Z2425,(R Z6546 u28 28),Z2425,Z2425⟩,⟨Z3437,(R Z7252 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7557,(R u65 Z25 65)⟩,⟨Z811,Z4937,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5636,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6806,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z290,Z4059,(R Z7753 u28 28),Z290⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5201,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1963 102),(R (R Z5808 u43 43) u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2877,Z6897,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5308,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2166,Z6010,Z2166,Z2166⟩,⟨Z3255,(R Z7097 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z652,(R Z4794 u76 76),Z652,Z652⟩,⟨(R u84 Z1431 84),Z5415,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,Z6658,Z2454,Z2454⟩,⟨Z3498,Z7289,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7605,(R u1 Z41 1)⟩,⟨Z882,Z4964,Z882,Z882⟩,⟨(R u36 Z1726 36),(R (R Z5754 u43 43) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2752,Z6831,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z319 71),Z4213,Z7802,(R u71 Z319 71)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z465,Z4627,Z465,Z465⟩,⟨Z1232,(R (R Z5343 u43 43) u107 107),Z1232,Z1232⟩,⟨(R u36 Z2260 36),(R Z6194 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4836 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5474 u43 43) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6727,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3564,Z7407,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,Z7663,(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5017,Z915,Z915⟩,⟨(R u36 Z1820 36),Z5771,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6852,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4262,Z7843,(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5274,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2047 36),Z5844,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7016,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z514,Z4710,Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),Z5380,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7208,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1582 93),Z5501,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7452 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7508,(R u1 Z13 1)⟩,⟨Z788,Z4922,Z788,Z788⟩,⟨Z1638,(R (R Z5621 u43 43) u107 107),Z1638,Z1638⟩,⟨(R Z2635 u52 52),Z6789,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3986 u76 76),Z7729,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),Z5049,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1902 102),(R (R Z5795 u43 43) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2862,Z6885,Z2862,Z2862⟩⟩,⟨⟨Z387,Z4430,Z387,Z387⟩,⟨(R u71 Z1169 71),Z5295,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),(R Z7072 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z599,(R Z4774 u76 76),Z599,Z599⟩,⟨Z1388,Z5401,Z1388,Z1388⟩,⟨Z2430,Z6578,Z2430,Z2430⟩,⟨Z3445,Z7258,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z4944,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5640,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6811,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z294,Z4091,(R Z7763 u28 28),Z294⟩,⟨(R Z1044 u29 29),Z5205,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5813 u43 43) u107 107),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6905,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4583,Z440,Z440⟩,⟨(R u84 Z1215 84),Z5312,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2185 u110 110),Z6030,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7122,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z657,(R Z4798 u76 76),Z657,Z657⟩,⟨(R Z1443 u76 76),(R (R Z5434 u43 43) u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,Z7613,(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4983,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1755 102),(R (R Z5758 u43 43) u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2761,Z6835,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4219 u43 43) u107 107),Z7812,(R u71 Z324 71)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z5832,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4643,Z483,Z483⟩,⟨(R Z1256 u29 29),Z5347,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6218,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3352,Z7155,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4861 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R (R Z5478 u43 43) u107 107),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R u57 Z2509 57),Z6734,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7423,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,Z7678,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5021 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1827 36),Z5777,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z6859,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4278 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5278 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u102 Z2058 102),Z5849,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3022 57),Z7023,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4722,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1336 u94 94),(R (R Z5384 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2336,Z6434,Z2336,Z2336⟩,⟨Z3390,Z7219,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z4879 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1588,Z5505,Z1588,Z1588⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3656,Z7462,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,Z7532,(R u1 Z17 1)⟩,⟨Z800,Z4929,Z800,Z800⟩,⟨(R (R Z1654 u94 94) u128 128),Z5625,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2645 116),Z6794,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z268,(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7741 u28 28),Z268⟩,⟨(R u84 Z1008 84),Z5054,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1923,(R (R Z5800 u43 43) u107 107),Z1923,Z1923⟩,⟨Z2866,Z6889,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),Z4455,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5299,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7078,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4780 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1392,Z5405,Z1392,Z1392⟩,⟨Z2441,Z6610,Z2441,Z2441⟩,⟨Z3469,Z7269,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7590 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4948,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z6818,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z4109,Z7777,(R u7 Z309 7)⟩,⟨Z1053,Z5212,Z1053,Z1053⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u116 Z2910 116),Z6912,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z453,(R (R Z4599 u43 43) u107 107),Z453,Z453⟩,⟨(R u84 Z1221 84),Z5320,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4811 u76 76),Z679,Z679⟩,⟨(R u93 Z1490 93),(R (R Z5464 u43 43) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2479 u64 64),Z6718,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3521,(R Z7355 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7626,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z4987,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1771 36),Z5762,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2770 u125 125),(R Z6841 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4225,Z7822,(R u71 Z328 71)⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5836,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6985,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4662,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1271 121),Z5351,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6322,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3359,Z7181,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4865 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,Z5484,Z1571,Z1571⟩,⟨(R u57 Z2521 57),Z6739,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,Z7438,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z7693 u28 28),Z141⟩,⟨Z943,(R (R Z5026 u43 43) u107 107),Z943,Z943⟩,⟨(R u36 Z1836 36),Z5781,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2836,Z6865,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4291,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5282 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2071 102),Z5856,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3045 121),Z7039,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4738 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R (R Z5388 u43 43) u107 107),Z1341,Z1341⟩,⟨(R (R Z2345 u110 110) u125 125),Z6502,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3418,Z7234,Z3418,Z3418⟩⟩,⟨⟨Z761,(R Z4887 u76 76),Z761,Z761⟩,⟨(R u93 Z1592 93),Z5609,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6760,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7467,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7542,(R u65 Z21 65)⟩,⟨(R Z807 u76 76),Z4933,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨Z2651,Z6799,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z286 102),(R Z4043 u76 76),(R Z7748 u28 28),(R u102 Z286 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5195,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1956 102),(R (R Z5804 u43 43) u107 107),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2873,Z6893,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4554 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨(R Z2160 u58 58),Z5994,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7088,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4786 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R Z2450 u107 107),Z6634,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨Z864,Z4953,Z864,Z864⟩,⟨Z1706,Z5650,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z6824,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4190,Z7797,(R u7 Z315 7)⟩,⟨(R u93 Z1064 93),Z5218,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1987 7),Z5822,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u128 128),Z6925,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z460,(R (R Z4612 u43 43) u107 107),Z460,Z460⟩,⟨(R u84 Z1225 84),Z5324,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2256 36),(R Z6130 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3325,Z7138,Z3325,Z3325⟩⟩,⟨⟨(R Z699 u94 94),(R Z4832 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5470,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2489,Z6723,Z2489,Z2489⟩,⟨Z3546,Z7378,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7639,(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R (R Z5012 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5767,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),(R Z6845 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4243,Z7827,(R u71 Z332 71)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z5840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7005,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z491,Z4683,Z491,Z491⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5376,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,Z6374,Z2310,Z2310⟩,⟨Z3376,Z7197,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1578,Z5493,Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7445 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3899,Z7707,(R u84 Z179 84)⟩,⟨(R u84 Z950 84),Z5033,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨Z2848,Z6870,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4309,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5286,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u121 Z3057 121),Z7045,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z551,(R Z4745 u76 76),Z551,Z551⟩,⟨Z1361,Z5392,Z1361,Z1361⟩,⟨Z2404,Z6518,Z2404,Z2404⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨Z774,(R Z4893 u76 76),Z774,Z774⟩,⟨Z1598,Z5613,Z1598,Z1598⟩,⟨Z2611,Z6774,Z2611,Z2611⟩,⟨Z3707,Z7471,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨Z783,(R Z4902 u76 76),Z783,Z783⟩,⟨(R u30 Z1620 30),(R (R Z5618 u43 43) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2632,Z6786,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3967,Z7715,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5041,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1898 102),(R (R Z5792 u43 43) u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2856,Z6878,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),Z4347,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5871,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7068,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4750 u76 76),Z564,Z564⟩,⟨Z1373,Z5397,Z1373,Z1373⟩,⟨(R Z2426 u43 43),(R Z6550 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3439,(R Z7253 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7563,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4939,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z5637,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2697 116),Z6807,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4070,(R Z7755 u28 28),(R u102 Z291 102)⟩,⟨(R u84 Z1017 84),Z5202,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1966 102),(R (R Z5810 u43 43) u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2878,Z6898,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4573,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5309,Z1210,Z1210⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z3256,Z7100,Z3256,Z3256⟩⟩,⟨⟨Z653,(R Z4795 u76 76),Z653,Z653⟩,⟨Z1433,Z5416,Z1433,Z1433⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,⟨Z3500,(R Z7297 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7607,(R u1 Z42 1)⟩,⟨Z884,Z4965,Z884,Z884⟩,⟨(R Z1737 u38 38),(R (R Z5755 u43 43) u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6832,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),Z4215,Z7804,(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),(R (R Z5238 u43 43) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1996 7),Z5827,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6952,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,Z4634,Z472,Z472⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨Z3339,Z7152,Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4837 u76 76),Z705,Z705⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5475 u43 43) u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2505 u128 128),Z6728,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3570,(R Z7413 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,Z7668,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨(R u36 Z1822 36),Z5772,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2816 126),Z6856,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4263,Z7847,(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2049 36),Z5845,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4714,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1317,Z5381,Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),Z6418,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7210,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1583 93),Z5502,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2550 121),Z6750,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7454,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7515,(R u1 Z14 1)⟩,⟨Z794,Z4924,Z794,Z794⟩,⟨Z1640,(R (R Z5622 u43 43) u107 107),Z1640,Z1640⟩,⟨(R u116 Z2640 116),Z6790,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3990 u76 76),Z7731,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5051,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1903 102),(R (R Z5796 u43 43) u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2863,Z6886,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4434 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),Z7074,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1389,Z5402,Z1389,Z1389⟩,⟨Z2431,Z6582,Z2431,Z2431⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z7581,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4945,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6813,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4094,(R Z7765 u28 28),(R u7 Z304 7)⟩,⟨Z1046,Z5206,Z1046,Z1046⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5814 u43 43) u107 107),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6906,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z444,(R (R Z4594 u43 43) u107 107),Z444,Z444⟩,⟨Z1217,Z5314,Z1217,Z1217⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨(R (R Z3260 u125 125) u128 128),Z7123,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4800 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6714,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,Z7325,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7614,(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z4984,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1756 102),(R (R Z5759 u43 43) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2766 u125 125),Z6836,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4220 u43 43) u107 107),Z7818,(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),Z5242,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2012 71),Z5833,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4646,Z484,Z484⟩,⟨(R u121 Z1265 121),Z5348,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6266,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4862 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R (R Z5479 u43 43) u107 107),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6735,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3602,Z7427,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,Z7684,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5023 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1829 36),Z5778,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,Z6860,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4280 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5279 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2059 102),Z5851,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3029 57),Z7027,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4723,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1337 u94 94),(R (R Z5385 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,Z6474,Z2339,Z2339⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R Z4883 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1589,Z5506,Z1589,Z1589⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7463,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,Z7535,(R u1 Z18 1)⟩,⟨Z804,Z4930,Z804,Z804⟩,⟨(R (R Z1655 u94 94) u128 128),Z5626,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z6795,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4022 u76 76),(R Z7743 u28 28),(R Z269 u38 38)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5055,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1951 102),(R (R Z5801 u43 43) u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2868,Z6890,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z401 1),Z4456,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1177,Z5301,Z1177,Z1177⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨Z3211,Z7079,Z3211,Z3211⟩⟩,⟨⟨Z629,(R Z4781 u76 76),Z629,Z629⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨Z2443,Z6614,Z2443,Z2443⟩,⟨Z3470,Z7272,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7591 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4949,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5647,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z6819 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z4115,Z7778,(R u7 Z310 7)⟩,⟨(R u93 Z1054 93),(R (R Z5213 u43 43) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),Z5819,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2916 116),Z6913,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z455,(R (R Z4602 u43 43) u107 107),Z455,Z455⟩,⟨Z1222,Z5321,Z1222,Z1222⟩,⟨(R u36 Z2253 36),Z6082,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4828 u76 76),Z680,Z680⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5467,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6719,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7627,(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z4988,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1791 u43 43),Z5764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2800 126),(R Z6842 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,Z7823,(R u71 Z329 71)⟩,⟨Z1105,Z5246,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5837,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6988,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4666,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5373 u43 43) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6330,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3372,(R Z7192 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4866 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,Z5485,Z1572,Z1572⟩,⟨(R u57 Z2525 57),Z6740,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3885,Z7698,(R u36 Z156 36)⟩,⟨(R u84 Z944 84),(R (R Z5027 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5782,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2838,Z6866,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z361 71),Z4299,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5283 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2072 102),Z5858,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3046 121),Z7040,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R Z4741 u76 76),Z547,Z547⟩,⟨Z1353,(R (R Z5389 u43 43) u107 107),Z1353,Z1353⟩,⟨(R (R Z2346 u110 110) u125 125),Z6506,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3422,Z7240,Z3422,Z3422⟩⟩,⟨⟨Z764,(R Z4888 u76 76),Z764,Z764⟩,⟨(R u93 Z1594 93),Z5610,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2598 116),Z6761,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3689,Z7468,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7547,(R u65 Z22 65)⟩,⟨Z808,Z4934,Z808,Z808⟩,⟨(R u1 Z1663 1),Z5631,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6801,Z2656,Z2656⟩⟩,⟨⟨Z287,Z4055,(R Z7749 u28 28),Z287⟩,⟨(R u84 Z1013 84),Z5198,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1957 102),(R (R Z5805 u43 43) u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2874,Z6894,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),Z4561,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z5305,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5998,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7090,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4789 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),Z5411,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2451,Z6638,Z2451,Z2451⟩,⟨Z3491,Z7283,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7596 u28 28),(R u1 Z38 1)⟩,⟨Z869,Z4956,Z869,Z869⟩,⟨Z1712,Z5651,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z6825,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4191,Z7798,(R u7 Z316 7)⟩,⟨(R u93 Z1067 93),Z5219,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1990 7),Z5823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6931,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,(R (R Z4614 u43 43) u107 107),Z461,Z461⟩,⟨(R u84 Z1226 84),Z5325,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u36 Z2257 36),Z6138,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3326,Z7140,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4833 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5471,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2498,Z6724,Z2498,Z2498⟩,⟨Z3547,Z7379,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7645 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5014,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5768,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2809 126),(R Z6847 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4246,Z7829,(R u71 Z333 71)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7009,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4691,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨Z2313,Z6382,Z2313,Z2313⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u29 29),Z5497,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2542 121),Z6744,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3639,(R Z7446 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3939 u43 43) u107 107),Z7708,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z952 84),Z5036,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z5786,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2851,Z6871,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),Z4311,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5288,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨(R Z1363 u28 28),Z5393,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,Z6530,Z2405,Z2405⟩,⟨Z3428,(R Z7248 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z777,(R Z4896 u76 76),Z777,Z777⟩,⟨Z1604,Z5614,Z1604,Z1604⟩,⟨Z2613,Z6780,Z2613,Z2613⟩,⟨Z3708,Z7473,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7494,(R u1 Z7 1)⟩,⟨Z784,(R Z4903 u76 76),Z784,Z784⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5619 u43 43) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2633,Z6787,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3974 u76 76),Z7719,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5044,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),(R (R Z5793 u43 43) u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,Z6880,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5872,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7069,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4768 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1375,Z5399,Z1375,Z1375⟩,⟨(R Z2427 u43 43),(R Z6554 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4942,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z5638,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u102 Z292 102),Z4082,(R Z7759 u28 28),(R u102 Z292 102)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨(R u102 Z1969 102),(R (R Z5811 u43 43) u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2888,Z6900,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4574,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨Z2177,Z6018,Z2177,Z2177⟩,⟨Z3257,Z7102,Z3257,Z3257⟩⟩,⟨⟨Z654,(R Z4796 u76 76),Z654,Z654⟩,⟨(R u84 Z1435 84),Z5417,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2461,Z6690,Z2461,Z2461⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7608,(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4981,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1743 102),(R (R Z5756 u43 43) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2757,Z6833,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4217 u43 43) u107 107),Z7808,(R u71 Z321 71)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,Z4638,Z473,Z473⟩,⟨(R u57 Z1239 57),Z5345,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2262 36),Z6206,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3341,Z7153,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5476 u43 43) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6731,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3572,Z7415,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7669,(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,Z5019,Z932,Z932⟩,⟨(R u36 Z1823 36),Z5773,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6857,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4274,Z7850,(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5276,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨(R u57 Z3019 57),Z7018,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4715,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1322,(R (R Z5382 u43 43) u107 107),Z1322,Z1322⟩,⟨Z2332,Z6422,Z2332,Z2332⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4875 u43 43) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z5503,Z1584,Z1584⟩,⟨(R u121 Z2551 121),Z6751,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z7458,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7518,(R u1 Z15 1)⟩,⟨Z798,Z4927,Z798,Z798⟩,⟨Z1649,(R (R Z5623 u43 43) u107 107),Z1649,Z1649⟩,⟨(R u116 Z2642 116),Z6792,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3998 u76 76),(R Z7737 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5052,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1905 102),(R (R Z5798 u43 43) u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2864,Z6887,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4435 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5297,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z5970,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),Z7075,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z621,(R Z4776 u76 76),Z621,Z621⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨Z2435,Z6586,Z2435,Z2435⟩,⟨Z3447,Z7267,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7588 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4946,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5642,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6814,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4098,(R Z7767 u28 28),(R u7 Z305 7)⟩,⟨(R Z1049 u29 29),Z5207,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5815 u43 43) u107 107),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6909,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4595 u43 43) u107 107),Z446,Z446⟩,⟨(R u84 Z1219 84),Z5317,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u110 110),(R Z6062 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7124,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R Z4803 u76 76),Z663,Z663⟩,⟨(R u93 Z1485 93),Z5439,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6716,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z7339,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7615,(R u65 Z63 65)⟩,⟨(R Z890 u20 20),Z4985,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1762 u100 100),(R (R Z5760 u43 43) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2767 u125 125),(R Z6839 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4222,Z7819,(R u71 Z326 71)⟩,⟨Z1088,Z5243,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5834,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,Z4656,Z485,Z485⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5349,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6270,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3355,Z7163,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R (R Z5480 u43 43) u107 107),Z1559,Z1559⟩,⟨(R u57 Z2516 57),Z6737,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,Z7436,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R Z7689 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5024 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z1831 36),Z5779,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2830,Z6863,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z342 7),Z4283,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5280 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z5853,Z2064,Z2064⟩,⟨(R u57 Z3031 57),Z7033,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4731,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1339 u94 94),(R (R Z5386 u43 43) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6478,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,Z7222,Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z4884 u76 76),Z758,Z758⟩,⟨(R u93 Z1590 93),Z5507,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6757,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7464,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7539,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),Z4931,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5628,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),(R Z6796 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4030 u76 76),(R Z7744 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z1010 84),Z5056,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1953 102),(R (R Z5802 u43 43) u107 107),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2869,(R Z6891 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z402 1),Z4462,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z5986,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z7082,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z631 93),(R Z4782 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,Z5407,Z1421,Z1421⟩,⟨(R Z2448 u107 107),Z6626,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3471,Z7273,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R Z7592 u28 28),Z35⟩,⟨(R u65 Z856 65),Z4950,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5648,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6821,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4117,Z7790,(R u7 Z312 7)⟩,⟨(R u93 Z1058 93),Z5214,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1984 7),Z5820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6920,Z2920,Z2920⟩⟩,⟨⟨Z456,(R (R Z4603 u43 43) u107 107),Z456,Z456⟩,⟨Z1223,Z5322,Z1223,Z1223⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3321,(R Z7133 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z683,(R (R (R Z4829 u43 43) u76 76) u107 107),Z683,Z683⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5468,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2485,Z6720,Z2485,Z2485⟩,⟨Z3525,Z7370,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,Z7629,(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4989,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5765,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2803 126),(R Z6843 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4239,Z7824,(R u71 Z330 71)⟩,⟨Z1106,(R (R Z5268 u43 43) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z5838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z6994 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4679,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1277 121),Z5374,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6334,Z2295,Z2295⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4867 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),Z5487,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7443,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3895 u76 76),Z7701,(R u36 Z159 36)⟩,⟨(R u84 Z947 84),(R (R Z5028 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5783,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2839,Z6868,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),Z4303,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R Z5284 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨(R u121 Z3048 121),Z7042,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R (R (R Z4742 u43 43) u76 76) u107 107),Z548,Z548⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨Z2401,Z6510,Z2401,Z2401⟩,⟨Z3424,Z7241,Z3424,Z3424⟩⟩,⟨⟨Z770,(R Z4891 u76 76),Z770,Z770⟩,⟨(R u93 Z1595 93),Z5611,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2599 116),(R Z6769 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3690,Z7469,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7548,(R u65 Z23 65)⟩,⟨(R Z809 u76 76),Z4935,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6802,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z288 102),Z4057,(R Z7750 u28 28),(R u102 Z288 102)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5199 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u102 Z1960 102),(R (R Z5806 u43 43) u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2875,Z6895,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z422 65),Z4563,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5306,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6002,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7091,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4790 u43 43) u76 76) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1427,Z5413,Z1427,Z1427⟩,⟨(R Z2452 u107 107),Z6642,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3493,Z7286,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7598,(R u1 Z39 1)⟩,⟨Z871,Z4959,Z871,Z871⟩,⟨(R u36 Z1714 36),Z5652,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2745 u61 61),Z6826,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4192,Z7799,(R u7 Z317 7)⟩,⟨Z1072,Z5220,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5824,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6936 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,(R (R Z4618 u43 43) u107 107),Z462,Z462⟩,⟨(R u84 Z1227 84),Z5326,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4834 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5472,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6725,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3550,Z7392,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R Z7648 u28 28),(R u65 Z71 65)⟩,⟨Z907,Z5015,Z907,Z907⟩,⟨(R Z1817 u107 107),Z5769,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6849,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z334,Z4247,Z7833,Z334⟩,⟨Z1121,Z5272,Z1121,Z1121⟩,⟨(R u36 Z2035 36),Z5842,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7011,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z496,Z4702,Z496,Z496⟩,⟨(R u30 Z1293 30),Z5378,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1580 93),Z5498,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2544 121),Z6745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7449 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3947,Z7712,Z194⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨(R Z1894 u38 38),Z5787,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2853,Z6874,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4334 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5289,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5866,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3069 u107 107),Z7048,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z555,(R Z4747 u76 76),Z555,Z555⟩,⟨(R Z1364 u28 28),Z5394,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,(R Z6538 u28 28),Z2409,Z2409⟩,⟨Z3430,(R Z7249 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z779,(R Z4899 u76 76),Z779,Z779⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨Z2626,Z6782,Z2626,Z2626⟩,⟨Z3710,Z7479,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7505,(R u1 Z12 1)⟩,⟨Z787,Z4921,Z787,Z787⟩,⟨Z1637,(R (R Z5620 u43 43) u107 107),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6788,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3982 u76 76),Z7723,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5046,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1900 102),(R (R Z5794 u43 43) u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2860,Z6884,Z2860,Z2860⟩⟩,⟨⟨Z386,Z4363,Z386,Z386⟩,⟨(R u71 Z1167 71),Z5294,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7071,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4771 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1386,Z5400,Z1386,Z1386⟩,⟨Z2429,Z6574,Z2429,Z2429⟩,⟨Z3443,(R Z7256 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7574,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R (R Z4943 u43 43) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),Z5639,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6810,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4086 u43 43) u107 107),(R Z7762 u28 28),(R u102 Z293 102)⟩,⟨Z1030,Z5204,Z1030,Z1030⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5812 u43 43) u107 107),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6903,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4575,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5311,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u110 110),Z6026,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7121,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4797 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u84 Z1438 84),Z5433,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,Z6698,Z2463,Z2463⟩,⟨Z3503,Z7313,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7612,(R u1 Z44 1)⟩,⟨(R Z886 u20 20),(R (R Z4982 u43 43) u107 107),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1744 102),(R (R Z5757 u43 43) u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2758,Z6834,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4218 u43 43) u107 107),Z7809,(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),Z5240,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2007 71),Z5831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4642,Z476,Z476⟩,⟨(R u57 Z1251 57),Z5346,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,Z6214,Z2280,Z2280⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4860 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5477 u43 43) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,⟨Z3574,Z7416,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,Z7674,(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z5020,Z935,Z935⟩,⟨(R u36 Z1825 36),Z5776,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),(R (R Z5277 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2054 u38 38),Z5848,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3020 57),Z7019,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4718,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1328,(R (R Z5383 u43 43) u107 107),Z1328,Z1328⟩,⟨Z2334,Z6430,Z2334,Z2334⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4877 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1586,Z5504,Z1586,Z1586⟩,⟨Z2556,Z6753,Z2556,Z2556⟩,⟨Z3651,Z7461,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7527 u28 28),(R u1 Z16 1)⟩,⟨Z799,(R (R Z4928 u43 43) u107 107),Z799,Z799⟩,⟨(R Z1653 u94 94),(R (R Z5624 u43 43) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2644 116),Z6793,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z247,(R Z4010 u76 76),(R Z7738 u28 28),Z247⟩,⟨(R u84 Z1007 84),Z5053,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1914,(R (R Z5799 u43 43) u107 107),Z1914,Z1914⟩,⟨Z2865,Z6888,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z395 1),Z4438,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z7077,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4777 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1391,Z5404,Z1391,Z1391⟩,⟨Z2437,Z6602,Z2437,Z2437⟩,⟨Z3449,Z7268,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7589 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4947,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5643,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6815,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4099,Z7769,(R u7 Z306 7)⟩,⟨(R u93 Z1051 93),Z5209,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5816 u43 43) u107 107),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u116 Z2905 116),Z6910,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z452,(R (R Z4598 u43 43) u107 107),Z452,Z452⟩,⟨(R u84 Z1220 84),(R (R Z5318 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u110 110),Z6070,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3263 u125 125),(R Z7129 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4804 u43 43) u76 76) u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1487 93),Z5442,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6717,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,Z7346,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z7623,(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4986,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1768 36),Z5761,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2769 u125 125),(R Z6840 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,Z7820,(R u71 Z327 71)⟩,⟨(R u30 Z1090 30),Z5244,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2016 71),Z5835,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4658,Z486,Z486⟩,⟨(R u121 Z1270 121),Z5350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6310 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,Z5482,Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z6738 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,Z7437,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R Z7690 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5025 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1833 36),Z5780,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2832,Z6864,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),Z4286,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5281 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2070 102),Z5855,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3033 57),Z7038,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4734 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1340 u94 94),(R (R Z5387 u43 43) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6494 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,Z7227,Z3415,Z3415⟩⟩,⟨⟨Z759,(R Z4885 u76 76),Z759,Z759⟩,⟨(R u93 Z1591 93),(R (R Z5608 u43 43) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6759,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7465,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7541,(R u65 Z20 65)⟩,⟨(R Z806 u76 76),Z4932,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5629,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),Z6798,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4042 u76 76),(R Z7747 u28 28),(R Z272 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5193,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1954 102),(R (R Z5803 u43 43) u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2872,Z6892,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5990 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7084,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4783 u76 76),Z632,Z632⟩,⟨(R u84 Z1422 84),Z5409,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2449 u107 107),Z6630,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,Z7274,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R Z7593 u28 28),(R u1 Z36 1)⟩,⟨Z859,Z4951,Z859,Z859⟩,⟨(R u65 Z1704 65),Z5649,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6822,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4119,Z7791,(R u7 Z314 7)⟩,⟨(R u93 Z1060 93),Z5215,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2923 116),(R Z6922 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z459,(R (R Z4610 u43 43) u107 107),Z459,Z459⟩,⟨Z1224,Z5323,Z1224,Z1224⟩,⟨Z2255,Z6126,Z2255,Z2255⟩,⟨Z3323,(R Z7136 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4831 u76 76),Z689,Z689⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5469,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2487,(R Z6721 u28 28),Z2487,Z2487⟩,⟨Z3545,Z7377,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7636,(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z4990,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z5766,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6844 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4240,Z7826,(R u71 Z331 71)⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5839,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6997 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4682,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5375,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2306,Z6370,Z2306,Z2306⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u29 29),Z5488,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2538 121),Z6742,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R Z7444 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3898,Z7705,(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z5032,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5784,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z363 71),Z4307,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5285,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z5861,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z550,(R Z4743 u76 76),Z550,Z550⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨Z2403,Z6514,Z2403,Z2403⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨Z771,(R Z4892 u76 76),Z771,Z771⟩,⟨Z1597,Z5612,Z1597,Z1597⟩,⟨(R u116 Z2602 116),Z6772,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,Z7470,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7553,(R u65 Z24 65)⟩,⟨(R Z810 u76 76),Z4936,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1668 1),Z5634,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z6805,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z289 102),Z4058,(R Z7751 u28 28),(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5200,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1962 102),(R (R Z5807 u43 43) u107 107),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2876,Z6896,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),Z4564,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5307,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,Z6006,Z2164,Z2164⟩,⟨Z3254,Z7096,Z3254,Z3254⟩⟩,⟨⟨Z647,(R Z4793 u76 76),Z647,Z647⟩,⟨(R u84 Z1429 84),Z5414,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2453 u107 107),Z6654,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3495,Z7287,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7601,(R u1 Z40 1)⟩,⟨Z873,Z4963,Z873,Z873⟩,⟨Z1720,(R (R Z5753 u43 43) u107 107),Z1720,Z1720⟩,⟨Z2749,(R Z6829 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),Z4204,Z7800,(R u71 Z318 71)⟩,⟨Z1076,Z5221,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5825,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z464,(R (R Z4619 u43 43) u107 107),Z464,Z464⟩,⟨Z1228,Z5342,Z1228,Z1228⟩,⟨(R u36 Z2259 36),Z6150,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4835 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5473 u43 43) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6726,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3559,Z7404,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7660,Z88⟩,⟨Z908,Z5016,Z908,Z908⟩,⟨(R u36 Z1819 36),Z5770,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2813 126),Z6851,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4255,Z7834,(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5273,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2036 36),Z5843,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7012,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z499,Z4704,Z499,Z499⟩,⟨(R u30 Z1305 30),Z5379,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6406,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7207,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4872 u43 43) u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1581 93),Z5499,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2547 121),Z6747,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7450 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3951,Z7713,(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5038,Z969,Z969⟩,⟨(R Z1896 u38 38),Z5788,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2854,Z6875,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4335 u43 43) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5868,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z7049,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4748 u76 76),Z557,Z557⟩,⟨(R Z1365 u28 28),Z5395,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,(R Z6542 u28 28),Z2415,Z2415⟩,⟨Z3434,(R Z7250 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z780,(R Z4900 u76 76),Z780,Z780⟩,⟨(R u30 Z1608 30),Z5616,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2629,(R Z6783 u28 28),Z2629,Z2629⟩,⟨Z3712,Z7483,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33568 ok33568)
